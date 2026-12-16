package polynomial

import "time"

// ParallelLoadTimeout exposes parallelLoadTimeout to external-package tests
// (package polynomial_test) so their wall-clock guards scale under the
// parallel shard gate exactly like in-package guards do.
func ParallelLoadTimeout(d time.Duration) time.Duration { return parallelLoadTimeout(d) }
