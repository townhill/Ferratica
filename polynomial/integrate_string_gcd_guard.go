package polynomial

// shouldCancelGCDInIntegrateString decides whether the pre-integration gcd
// cancellation step should divide by the computed gcd.
//
// We always cancel non-constant gcd factors. For constant gcds (units), we only
// cancel when the unit is small; large unit scaling from Euclidean/poly gcd can
// blow up coefficient sizes without changing the mathematical function.
func shouldCancelGCDInIntegrateString(gcd *PolyOverField) bool {
	if gcd == nil || gcd.IsZero() {
		return false
	}
	if gcd.Degree() > 0 {
		return true
	}
	if gcd.Degree() < 0 {
		return false
	}
	if gcd.Const == nil {
		return false
	}
	rat := extractConstantRational(gcd.Const)
	if rat == nil {
		return false
	}

	// Small rational unit constants are safe/useful for nicer output; large units
	// are skipped to prevent coefficient explosion in downstream Hermite/RT steps.
	const maxUnitBitLen = 20
	numBits := rat.Num().BitLen()
	denBits := rat.Denom().BitLen()
	return numBits <= maxUnitBitLen && denBits <= maxUnitBitLen
}
