package algebraic

// init wires the automatic good-reduction evidence provider into the
// principal divisor testing pipeline.
//
// When principalDivisorGenerator (log_divisor.go) encounters a divisor
// without ReducedOrders, it calls reducedOrderEvidenceProvider (if set)
// to populate them. This init registers a production provider that uses
// Trager Ch.6 good reduction to compute reduced orders at two primes.
func init() {
	reducedOrderEvidenceProvider = autoComputeReducedOrders
}

// autoComputeReducedOrders attempts to compute ReducedDivisorOrder data for
// a divisor D using the Trager Ch.6 pipeline.
//
// If good reduction primes can be found and divisor class orders computed,
// the results are attached to D.ReducedOrders. If anything fails, returns nil
// (no evidence, falling back to brute-force search).
func autoComputeReducedOrders(D *Divisor, basis *IntegralBasis) []ReducedDivisorOrder {
	if D == nil || basis == nil {
		return nil
	}

	// Only attempt for genus > 0 (genus 0 always has trivial class group)
	g := Genus(basis)
	if g == 0 {
		return nil
	}

	dc := NewDivisorClass(D, basis)
	if dc == nil {
		return nil
	}

	orders, err := ComputeReducedOrders(dc, basis)
	if err != nil || len(orders) < 2 {
		return nil
	}

	return orders
}
