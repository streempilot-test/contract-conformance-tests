#[cfg(test)]
mod tests {
    use loom::sync::{Arc, Mutex};
    use loom::sync::atomic::{AtomicU64, Ordering};
    use loom::thread;
    // Generated from exact pinned production source by prepare.py.
    include!("issuer.generated.rs");
    mod ledger { include!("ledger.generated.rs"); }
    use ledger::CompletionLedger;

    #[test]
    fn issuer_final_two_ids_are_unique_and_exhaustion_absorbs() {
        loom::model(|| {
            let c = Arc::new(AtomicU64::new(u64::MAX - 2));
            let mut threads = Vec::new();
            for _ in 0..3 {
                let c = c.clone();
                threads.push(thread::spawn(move || allocate_issuer(&c)));
            }
            let mut ids = Vec::new();
            let mut denied = 0;
            for t in threads {
                match t.join().unwrap() {
                    Ok(id) => ids.push(id),
                    Err(e) => { assert_eq!(e, "queue issuer exhausted"); denied += 1; }
                }
            }
            ids.sort_unstable();
            assert_eq!(ids, vec![u64::MAX - 2, u64::MAX - 1]);
            assert_eq!(denied, 1);
            assert!(allocate_issuer(&c).is_err());
            assert_eq!(c.load(Ordering::Relaxed), u64::MAX);
        });
    }

    #[test]
    fn duplicate_ack_and_reused_operation_are_serialized() {
        loom::model(|| {
            let mut l = CompletionLedger::new(7, 1).unwrap();
            let old = l.register(1).unwrap();
            let mut peer = CompletionLedger::new(7, 1).unwrap();
            let foreign = peer.register(1).unwrap();
            let shared = Arc::new(Mutex::new(l));
            let a = shared.clone();
            let first = old.clone();
            let t1 = thread::spawn(move || {
                let mut l = a.lock().unwrap();
                if l.complete(&first).is_ok() {
                    let fresh = l.register(1).unwrap();
                    assert!(l.complete(&first).is_err());
                    Some(fresh)
                } else { None }
            });
            let b = shared.clone();
            let second = old.clone();
            let t2 = thread::spawn(move || {
                let mut l = b.lock().unwrap();
                assert!(l.complete(&foreign).is_err());
                if l.complete(&second).is_ok() {
                    let fresh = l.register(1).unwrap();
                    assert!(l.complete(&second).is_err());
                    Some(fresh)
                } else { None }
            });
            let a = t1.join().unwrap();
            let b = t2.join().unwrap();
            assert_ne!(a.is_some(), b.is_some());
            let fresh = a.or(b).unwrap();
            let mut l = shared.lock().unwrap();
            assert!(!l.is_empty());
            assert!(l.complete(&old).is_err());
            l.complete(&fresh).unwrap();
            assert!(l.is_empty());
        });
    }
}
