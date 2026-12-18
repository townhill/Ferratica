package modular

import "sync"

// panicRelay carries the first panic of a worker goroutine to the goroutine that waits for the
// workers, which panics again with the same value. A panic in a worker would otherwise end the
// process, past any recover of the caller (the groebner command recovers panics into an error
// report, as it did when the computation ran on the caller's goroutine).
type panicRelay struct {
	mu  sync.Mutex
	val any
}

// catch is deferred by each worker. At the first panic it records the value and runs onPanic, if
// not nil, to stop the other workers.
func (r *panicRelay) catch(onPanic func()) {
	v := recover()
	if v == nil {
		return
	}
	r.mu.Lock()
	first := r.val == nil
	if first {
		r.val = v
	}
	r.mu.Unlock()
	if first && onPanic != nil {
		onPanic()
	}
}

// rethrow panics with the recorded value, if any. Call it once the workers have finished.
func (r *panicRelay) rethrow() {
	r.mu.Lock()
	v := r.val
	r.mu.Unlock()
	if v != nil {
		panic(v)
	}
}
