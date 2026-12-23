package polynomial

import "testing"

// Ferratica-6nbz4: the field certificate for a tower of nested radicals
// (nested_radical_field_certificate.go) and the exact certificate of an answer in such a tower.

// nestedTowerStep is one radical y^index = radicand of a test tower; the radicand is written in x,
// the monomial w and the earlier generators.
type nestedTowerStep struct {
	name     string
	index    int
	radicand string
}

// nestedTestTower is Q(x, w) with w an exponential monomial, then the given radicals in order.
func nestedTestTower(t *testing.T, steps ...nestedTowerStep) *DifferentialField {
	t.Helper()
	field := NewDifferentialField("x")
	field.Extensions = append(field.Extensions, &Extension{Var: "w", Type: ExtensionExp})
	for _, s := range steps {
		minimal := NewPolyOverFieldMonomial(s.name, NewRationalOne(), s.index).
			Add(NewPolyOverFieldConst(mustParseRational(t, s.radicand).Neg()))
		field.Extensions = append(field.Extensions, &Extension{Var: s.name, Type: ExtensionAlgebraic, MinimalPoly: minimal})
	}
	return field
}

func TestNestedRadicalTowerFieldCertificate(t *testing.T) {
	for _, tc := range []struct {
		name  string
		steps []nestedTowerStep
		want  bool
	}{
		// sqrt(x + sqrt(x + w)): the norm of x + y2 is x^2 - x - w, of valuation 1 at itself.
		{"two square roots", []nestedTowerStep{{"y2", 2, "x+w"}, {"y3", 2, "x+y2"}}, true},
		{"three square roots", []nestedTowerStep{{"y2", 2, "x+w"}, {"y3", 2, "x+y2"}, {"y4", 2, "x+y3"}}, true},
		{"cube root over a square root", []nestedTowerStep{{"y2", 2, "x+w"}, {"y3", 3, "x+y2"}}, true},
		{"square root over a cube root", []nestedTowerStep{{"y2", 3, "x+w"}, {"y3", 2, "x+y2"}}, true},
		{"fourth root over a square root", []nestedTowerStep{{"y2", 2, "x+w"}, {"y3", 4, "x+y2"}}, true},
		{"rational nested radicand", []nestedTowerStep{{"y2", 2, "x+w"}, {"y3", 2, "(1+y2)/(x-y2)"}}, true},
		// Step (ii): an unrelated square root of an element of K0 next to the nested pair.
		{"unrelated base square root", []nestedTowerStep{{"y2", 2, "x+w"}, {"y3", 2, "x"}, {"y4", 2, "1+y2"}}, true},
		// Step (i): an unrelated cube root has index prime to 2.
		{"unrelated cube root", []nestedTowerStep{{"y2", 2, "x+w"}, {"y3", 3, "x"}, {"y4", 2, "1+y2"}}, true},

		// REDUCIBLE towers: every one must be declined.
		// (x + y2)^2: the radicand is a square in K0(y2), its norm (x^2 - w)^2.
		{"radicand a square below", []nestedTowerStep{{"y2", 2, "w"}, {"y3", 2, "x^2+w+2*x*y2"}}, false},
		// y4^2 = x*(1+y2) with y3^2 = 1+y2 and y5^2 = x adjoined: y4 = +-y3*y5.
		{"product of two earlier radicals", []nestedTowerStep{{"y2", 2, "x+w"}, {"y3", 2, "1+y2"}, {"y5", 2, "x"}, {"y4", 2, "x*(1+y2)"}}, false},
		// The same nested radicand twice.
		{"repeated nested radical", []nestedTowerStep{{"y2", 2, "x+w"}, {"y3", 2, "1+y2"}, {"y4", 2, "1+y2"}}, false},
		// A field (the product (2+y2)*(2-y2) = 4-x-w is not a square), but the second nested square
		// root sits beside a nested one, which neither step (i) nor step (ii) covers: a decline.
		{"conjugate pair the criterion cannot decide", []nestedTowerStep{{"y2", 2, "x+w"}, {"y3", 2, "2+y2"}, {"y4", 2, "2-y2"}}, false},
		// (1+y2)^3 under a cube root.
		{"cube below a cube root", []nestedTowerStep{{"y2", 2, "x+w"}, {"y3", 3, "1+3*y2+3*(x+w)+y2*(x+w)"}}, false},
		// -4*(x+y2)^4 under a fourth root: X^4 + 4b^4 factors (Lang VI §9, end of p.298).
		{"minus four times a fourth power", []nestedTowerStep{{"y2", 2, "x+w"}, {"y3", 4, "-4*((x+y2)^2)^2"}}, false},
		// A radicand naming a variable that is no generator of the tower.
		{"unknown variable", []nestedTowerStep{{"y2", 2, "x+w"}, {"y3", 2, "x+q"}}, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			field := nestedTestTower(t, tc.steps...)
			if !fieldHasNestedRadicand(field, nil) && tc.name != "unknown variable" {
				t.Fatalf("the tower has no nested radicand; the test does not reach the new code")
			}
			if got := builderSquareRootsKummerIndependentWith(field, "x", nil, true, nil); got != tc.want {
				t.Errorf("field certificate = %v, want %v", got, tc.want)
			}
		})
	}
}

// A tower without a nested radicand keeps the Kummer square-class test.
func TestNestedRadicalCertificateLeavesFlatTowersAlone(t *testing.T) {
	flat := nestedTestTower(t, nestedTowerStep{"y2", 2, "x+w"}, nestedTowerStep{"y3", 2, "x"})
	if fieldHasNestedRadicand(flat, nil) {
		t.Fatal("a flat tower was read as nested")
	}
	if !builderSquareRootsKummerIndependentWith(flat, "x", nil, true, nil) {
		t.Error("independent square roots sqrt(x+w), sqrt(x) were not certified")
	}
	dependent := nestedTestTower(t, nestedTowerStep{"y2", 2, "x+w"}, nestedTowerStep{"y3", 2, "x"}, nestedTowerStep{"y4", 2, "x*(x+w)"})
	if builderSquareRootsKummerIndependentWith(dependent, "x", nil, true, nil) {
		t.Error("dependent square roots were certified independent")
	}
}

func TestNestedRadicalNormIsTheProductOverConjugates(t *testing.T) {
	// N(x + y2) = (x + y2)(x - y2) = x^2 - (x + w) over y2^2 = x + w, and the norm of x + y3 from
	// Q(x,w)(y2)(y3), y3^2 = x + y2, is N_{y2}((x^2 - x) - y2) = (x^2 - x)^2 - (x + w).
	y2 := &nestedRadicalGen{name: "y2", index: 2, radicand: mustParseRational(t, "x+w"), deps: map[string]bool{}}
	y3 := &nestedRadicalGen{name: "y3", index: 2, radicand: mustParseRational(t, "x+y2"), deps: map[string]bool{"y2": true}}
	for _, tc := range []struct {
		element string
		chain   []*nestedRadicalGen
		want    string
	}{
		{"x+y2", []*nestedRadicalGen{y2}, "x^2-x-w"},
		{"x+y3", []*nestedRadicalGen{y3, y2}, "(x^2-x)^2-x-w"},
		{"x", []*nestedRadicalGen{y3, y2}, "x^4"},
		{"1/(x+y2)", []*nestedRadicalGen{y2}, "1/(x^2-x-w)"},
	} {
		got, ok := nestedRadicalNorm(mustParseRational(t, tc.element), tc.chain)
		if !ok {
			t.Errorf("norm of %s: not computed", tc.element)
			continue
		}
		want := mustParseRational(t, tc.want)
		if !got.Sub(want).IsZero() && !got.Add(want).IsZero() {
			t.Errorf("norm of %s = %s, want +-(%s)", tc.element, got, tc.want)
		}
	}
}

// The exact certificate of a shipped string, in a nested tower: the right answer is certified and
// a wrong one is not (the certificate is a zero test in the field, so no wrong answer can pass).
func TestExactCertificateInNestedRadicalTower(t *testing.T) {
	for _, tc := range []struct {
		name, integrand, answer string
		want                    bool
	}{
		{"exp tower", "2*x*sqrt(1 + sqrt(x + exp(x))) + x^2*(1 + exp(x))/(4*sqrt(x + exp(x))*sqrt(1 + sqrt(x + exp(x))))",
			"sqrt(sqrt(exp(x) + x) + 1)*x^2", true},
		{"exp tower, wrong by x", "2*x*sqrt(1 + sqrt(x + exp(x))) + x^2*(1 + exp(x))/(4*sqrt(x + exp(x))*sqrt(1 + sqrt(x + exp(x))))",
			"sqrt(sqrt(exp(x) + x) + 1)*x^2 + x", false},
		{"exp tower, wrong power", "2*x*sqrt(1 + sqrt(x + exp(x))) + x^2*(1 + exp(x))/(4*sqrt(x + exp(x))*sqrt(1 + sqrt(x + exp(x))))",
			"sqrt(sqrt(exp(x) + x) + 1)*x^3", false},
		{"log tower", "sqrt(x + sqrt(x + log(x))) + x*(1 + (1 + 1/x)/(2*sqrt(x + log(x))))/(2*sqrt(x + sqrt(x + log(x))))",
			"x*sqrt(x + sqrt(x + log(x)))", true},
		{"log tower, wrong sign inside", "sqrt(x + sqrt(x + log(x))) + x*(1 + (1 + 1/x)/(2*sqrt(x + log(x))))/(2*sqrt(x + sqrt(x + log(x))))",
			"x*sqrt(x - sqrt(x + log(x)))", false},
		{"purely algebraic", "(1 + 1/(2*sqrt(x)))/(2*sqrt(x + sqrt(x)))", "sqrt(x + sqrt(x))", true},
		{"purely algebraic, wrong by a constant factor", "(1 + 1/(2*sqrt(x)))/(2*sqrt(x + sqrt(x)))", "2*sqrt(x + sqrt(x))", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			cert, ok := preExactExactFieldCertificateWith(tc.integrand, tc.answer, "x", true)
			got := ok && cert != nil && cert.Certifies()
			if got != tc.want {
				t.Errorf("certificate = %v, want %v", got, tc.want)
			}
		})
	}
}
