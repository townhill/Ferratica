package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

// Ferratica-r0v2w. RUBI 6.3 (Parametric) coth(x)/sqrt(a+b*tanh(x)^2+c*tanh(x)^4) ran for
// more than 14 minutes at 1.4 GB/s of allocation. The parametric torsion rescue
// (algebraic/quadratic_torsion_parametric.go) took gcd(den, Norm(A - z*D')) by a Euclidean remainder
// sequence over E[x], E = Q(a,b,c)[z]/(P), with P = 4a(a+b+c)*z^4 - (5a+4b+4c)*z^2 + 1. Each step
// inverts a leading coefficient in E, and those swell: 10, 4, 46, 724 terms by step four. The
// elimination budget of that arithmetic metered mul, add and sub but not the inversion, and the
// Bareiss solve inside the inversion charged an update only after forming its two products.
//
// Now the inversion is charged to the budget, the solve charges its products before it forms them, and
// one inversion is capped. The rescue declines (a decline, never a verdict), and the route after the
// core answers the row in closed form.

const r0v2wOrbit = "(4*a^2+(4*b+4*c)*a)*z^4+(-5*a-4*b-4*c)*z^2+1"

func r0v2wElement(t *testing.T, expr string) (*RationalFunc, *PolyOverField) {
	t.Helper()
	minPoly, err := parseStandalonePoly(r0v2wOrbit, "z")
	if err != nil {
		t.Fatalf("orbit: %v", err)
	}
	elem, err := parseStandalonePoly(expr, "z")
	if err != nil {
		t.Fatalf("element %q: %v", expr, err)
	}
	num, err := polyOverFieldToPolyMV(elem)
	if err != nil {
		t.Fatalf("element %q: %v", expr, err)
	}
	return NewRationalFunc(num, NewPolyConst(big.NewRat(1, 1))), minPoly
}

// A limit <= 0 only accounts: the result is InvertInK's, and it is an inverse.
func TestInvertInKWithWorkLimitAgreesWithInvertInK(t *testing.T) {
	for _, expr := range []string{"z", "z^2+1", "(a+b)*z^2+c"} {
		t.Run(expr, func(t *testing.T) {
			elem, minPoly := r0v2wElement(t, expr)
			want, err := InvertInK(elem, minPoly, "z")
			if err != nil {
				t.Fatalf("InvertInK: %v", err)
			}
			got, spent, err := InvertInKWithWorkLimit(elem, minPoly, "z", 0)
			if err != nil {
				t.Fatalf("InvertInKWithWorkLimit: %v", err)
			}
			if spent <= 0 {
				t.Fatalf("no work accounted")
			}
			if !got.Sub(want).Simplify().IsZero() {
				t.Fatalf("metered inverse %s differs from %s", got, want)
			}
			if one := MultiplyInK(elem, got, minPoly, "z").Simplify(); !one.Sub(NewRationalOne()).Simplify().IsZero() {
				t.Fatalf("element times inverse is %s, not 1", one)
			}
			// A limit above the work spent changes nothing.
			again, _, err := InvertInKWithWorkLimit(elem, minPoly, "z", 16*spent+16)
			if err != nil || !again.Sub(want).Simplify().IsZero() {
				t.Fatalf("limit above the work spent: %v, %v", again, err)
			}
		})
	}
}

// A swollen element is declined with the budget error, before the solve multiplies its entries.
func TestInvertInKWithWorkLimitDeclinesSwollenElement(t *testing.T) {
	swollen := []string{
		"(a+b+c+1)^6*z^3+((a-b+2*c)^6+1)*z^2+(a+2*b-c)^5*z+(a*b*c+1)^4",
		"(a+2*b+3*c)^7*z^3+(a-b)^6*z+(a+b*c)^5",
		"((a+b)^5+c^5+1)*z^2+(a*b+b*c+c*a+1)^4*z+(a-c)^6",
	}
	for _, expr := range swollen {
		t.Run(expr, func(t *testing.T) {
			elem, minPoly := r0v2wElement(t, expr)
			const limit = 1 << 10
			inv, spent, err := InvertInKWithWorkLimit(elem, minPoly, "z", limit)
			if err == nil {
				t.Fatalf("inverted within %d units (spent %d): %d terms", limit, spent, countPolyMVTerms(inv.Num))
			}
			if !IsCoefficientWorkBudgetError(err) {
				t.Fatalf("want the work budget decline, got: %v", err)
			}
			if spent <= limit {
				t.Fatalf("declined at %d units, not past the limit %d", spent, limit)
			}
		})
	}
}

// The Bareiss pre-charge is opt-in: the meters of the existing callers account exactly as before.
func TestFieldWorkMeterBareissPrechargeIsOptIn(t *testing.T) {
	p, err := parseStandalonePoly("(a+b+c)^3*z", "z")
	if err != nil {
		t.Fatal(err)
	}
	entry := p.LeadingCoeff()
	weight := rationalFuncCoefficientWeight(entry)

	plain := newFieldWorkMeter(1)
	if err := plain.chargeBareissUpdate(entry, entry, entry, entry); err != nil || plain.spentWork() != 0 {
		t.Fatalf("a meter that did not opt in was charged: spent %d, err %v", plain.spentWork(), err)
	}
	opted := newFieldWorkMeter(0)
	opted.prechargeBareiss = true
	if err := opted.chargeBareissUpdate(entry, entry, entry, entry); err != nil {
		t.Fatalf("accounting-only meter declined: %v", err)
	}
	if want := 2 * weight * weight; opted.spentWork() != want {
		t.Fatalf("spent %d, want the two products %d", opted.spentWork(), want)
	}
	tight := newFieldWorkMeter(weight)
	tight.prechargeBareiss = true
	if err := tight.chargeBareissUpdate(entry, entry, entry, entry); !IsCoefficientWorkBudgetError(err) {
		t.Fatalf("want a decline before the products are formed, got %v", err)
	}
}

// The reported row and its family end in a closed form that differentiates back to the integrand,
// and a copy scaled by 11/10 is refuted.
func TestCothOverSqrtTanhBiquadraticFamilyTerminates(t *testing.T) {
	rows := []string{
		"coth(x)/sqrt(a+b*tanh(x)^2+c*tanh(x)^4)", // RUBI 6.3, the reported hang
		"tanh(x)/sqrt(a+b*tanh(x)^2+c*tanh(x)^4)",
		"coth(x)/sqrt(a+b*tanh(x)^2+tanh(x)^4)",
	}
	for _, row := range rows {
		t.Run(row, func(t *testing.T) {
			got, err := IntegrateStringWithParams(row, "x", []string{"a", "b", "c"})
			if err != nil {
				t.Fatalf("integrate: %v", err)
			}
			if IsNoElementaryAnswerOutput(got) || strings.TrimSpace(got) == "" {
				t.Fatalf("no antiderivative: %q", got)
			}
			if !RubiResultEquivalent(row, "x", got, "") {
				t.Fatalf("the answer is not certified against the integrand: %s", got)
			}
			if RubiResultEquivalent(row, "x", "(11/10)*("+got+")", "") {
				t.Fatalf("a tampered answer was accepted: the check has no power on %s", row)
			}
		})
	}
}
