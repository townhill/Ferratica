package polynomial

import (
	"errors"
	"testing"

	"ferratica/parser"
)

func mustBuildPolyOverFieldForTest(t *testing.T, expr, mainVar string) *PolyOverField {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("Parse(%q) errors: %v", expr, errs)
	}
	p, err := BuildPolyOverField(parsed, mainVar)
	if err != nil {
		t.Fatalf("BuildPolyOverField(%q, %q) failed: %v", expr, mainVar, err)
	}
	return p
}

func TestTragerSpecializationLift_SplitOverExtensionIsNotAVerdict(t *testing.T) {
	// y^4 - 2*x^2 is irreducible over Q(x)[y], but not absolutely irreducible:
	// over Q(sqrt(2)) it splits as (y^2 - sqrt(2)*x)(y^2 + sqrt(2)*x). Every
	// specialization therefore splits over the seed field Q(2^(1/4)). A split
	// specialization proves nothing on its own (y^2 - 2x^2 - 2 splits at x = 1
	// and is absolutely irreducible), so the lift must not decide here. It used
	// to return (false, true) from that split, by luck.
	f := mustBuildPolyOverFieldForTest(t, "y^4 - 2*x^2", "y")

	abs, decided := isAbsolutelyIrreducibleByTragerSpecializationLift(f, "x", "y")
	if decided {
		t.Fatalf("specialization/lift decided %v without a certificate", abs)
	}
}

func TestTragerSpecializationLift_LinearSpecializationFactorFastPath(t *testing.T) {
	// At x=0, y^2 - x^2 - 1 specializes to y^2 - 1, which has linear factors.
	// Trager Ch.3 §2 step 3 returns absolute irreducibility in this case.
	f := mustBuildPolyOverFieldForTest(t, "y^2 - x^2 - 1", "y")

	abs, decided := isAbsolutelyIrreducibleByTragerSpecializationLift(f, "x", "y")
	if !decided {
		t.Fatal("expected specialization/lift workflow to decide")
	}
	if !abs {
		t.Fatal("expected absolutely irreducible classification")
	}
}

func TestIsAbsolutelyIrreducibleBivariate_UsesSpecializationLiftWithSwappedMainVar(t *testing.T) {
	// Orientation handling, with x as main variable. y^2 - 2x^2 - 2 with the
	// roles swapped: x^2 - 2y^2 - 2 is a smooth conic, absolutely irreducible,
	// decided by a specialization that stays irreducible over Q(w).
	f := mustBuildPolyOverFieldForTest(t, "x^2 - 2*y^2 - 2", "x")

	abs, err := IsAbsolutelyIrreducibleBivariate(f, "x", "y")
	if err != nil {
		t.Fatalf("IsAbsolutelyIrreducibleBivariate failed: %v", err)
	}
	if !abs {
		t.Fatal("expected absolutely irreducible result")
	}

	// The split family x^4 - 2y^2 has no certificate either way yet.
	g := mustBuildPolyOverFieldForTest(t, "x^4 - 2*y^2", "x")
	if abs, err := IsAbsolutelyIrreducibleBivariate(g, "x", "y"); !errors.Is(err, ErrIrreducibilityUndecided) {
		t.Fatalf("IsAbsolutelyIrreducibleBivariate(x^4 - 2y^2) = (%v, %v), want ErrIrreducibilityUndecided", abs, err)
	}
}
