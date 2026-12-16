package polynomial

import "testing"

// Branch place regression: for y^2 = x, x=0 is a branch point.
// The integrand 1/(x*sqrt(x)) has a pole above that branch point, but the
// integral is elementary and has no log term:
//
//	∫ 1/(x*sqrt(x)) dx = -2/sqrt(x).
//
// This ensures Trager-style algebraic integration (integral basis + log-part)
// does not incorrectly introduce a logarithmic part at a branch place.
func TestTrager_BranchPlacePole_NoLogNeeded(t *testing.T) {
	res, err := IntegrateString("1/(x*sqrt(x))", "x")
	if err != nil {
		t.Fatalf("IntegrateString error: %v", err)
	}
	ver := VerifyByDifferentiation("1/(x*sqrt(x))", res, "x")
	if !ver.Valid {
		t.Fatalf("verification failed: %s (anti=%q)", ver.Details, res)
	}
}

func TestBranchResidueGuard_DetectsSimpleBranchResidueCandidate(t *testing.T) {
	// y^2 = x, h = 1/x.
	// At the branch place above x=0, ord_p(h dx) = -1, so nonzero branch residue is possible.
	x := NewPolyVar("x")
	ext := &RadicalExtension{
		Var:      "y",
		Degree:   2,
		Radicand: NewRationalFunc(x, polyOne),
	}
	h := NewRationalFunc(polyOne, x)

	if !hasPotentialNonZeroBranchResidue(h, ext, "x") {
		t.Fatalf("expected branch-residue guard to detect possible simple branch residue")
	}
}

func TestBranchResidueGuard_ZeroResidueBranchPoleCase(t *testing.T) {
	// y^2 = x, h = 1/(x*y) (the branch-place regression case).
	// This has a branch pole but no simple-residue obstruction at that branch place.
	x := NewPolyVar("x")
	y := NewPolyVar("y")
	ext := &RadicalExtension{
		Var:      "y",
		Degree:   2,
		Radicand: NewRationalFunc(x, polyOne),
	}
	h := NewRationalFunc(polyOne, x.Mul(y))

	if hasPotentialNonZeroBranchResidue(h, ext, "x") {
		t.Fatalf("did not expect simple branch-residue obstruction for 1/(x*y)")
	}
}
