package polynomial

import (
	"fmt"
	"math/big"
	"math/rand"
	"testing"
)

// Ferratica-8rv3v: the point proof of D(f) != 0 over a tower with algebraic function generators
// (algebraic_tower_point_proof.go).

type towerStep8rv3v struct {
	constant string // minimal polynomial of an algebraic constant
	relation string // rhs of name^degree = rhs, an algebraic extension
	degree   int
	deriv    string // D(name) of a primitive
	name     string
}

func tower8rv3v(t *testing.T, steps ...towerStep8rv3v) *DifferentialField {
	t.Helper()
	field := NewDifferentialField("x")
	for _, s := range steps {
		var err error
		switch {
		case s.constant != "":
			err = field.AddAlgebraicConstant(mustParseRational(t, s.constant).Num, s.name, 0)
		case s.relation != "":
			rhs := NewPolyOverFieldConst(mustParseRational(t, s.relation).Neg())
			err = field.AddAlgebraicExtension(NewPolyOverFieldMonomial(s.name, rationalOne, s.degree).Add(rhs), s.name)
		default:
			err = field.AddPrimitiveExtension(mustParseRational(t, s.deriv), s.name)
		}
		if err != nil {
			t.Fatalf("adding %+v: %v", s, err)
		}
	}
	field.SyncDerivationFromExtensions()
	return field
}

// The tower of the by-parts remainders of acsc(x)/(x*(1+x)^(3/2)): y1 = sqrt(1+x), a logarithm over it,
// y3 = sqrt(x^2-1), a second logarithm.
func acscTower8rv3v(t *testing.T) *DifferentialField {
	return tower8rv3v(t,
		towerStep8rv3v{name: "y1", relation: "x + 1", degree: 2},
		towerStep8rv3v{name: "t2", deriv: "(-x + 2*y1^2 - 2*y1)/(y1*x^2 + (-2*y1^2 + 2*y1)*x)"},
		towerStep8rv3v{name: "y3", relation: "x^2 - 1", degree: 2},
		towerStep8rv3v{name: "t4", deriv: "1/(2*y1^2 + 2*y1)"},
	)
}

type towerCase8rv3v struct {
	name        string
	field       func(*testing.T) *DifferentialField
	constants   []string // zero derivative, some only modulo the relations
	nonconstant []string // D(f) != 0, and the point proof must find it
}

var towerCases8rv3v = []towerCase8rv3v{
	{
		name:  "acsc half-power tower",
		field: acscTower8rv3v,
		constants: []string{
			"7", "y1^2 - x", "y3^2/(x^2 - 1)", "(y1^2 - x)*t2/t2", "t2*y1^2 - t2*x - t2",
			"y1*x/(y1^3 - y1)", "(y3^2 - x^2)/(y1^4 - x^2 - 2*x)", "(y3*y1^2 - y3*x)/y3",
		},
		nonconstant: []string{
			"x", "y1", "y3", "t2", "t4", "t2/t4", "y1*y3", "t2 - t4",
			// An input of the 3/2 row; its derivative alone takes 0.3-0.5 s.
			"((-2*y1^2*x^2 + (2*y1^3 - 2*y1^2)*x)*t2 - 4*y1*x^2 + (4*y1^2 - 4*y1)*x)/((y3*x - 2*y3*y1^2 + 2*y3*y1)*t2)",
		},
	},
	{
		name: "cube root",
		field: func(t *testing.T) *DifferentialField {
			return tower8rv3v(t, towerStep8rv3v{name: "y1", relation: "x + 1", degree: 3}, towerStep8rv3v{name: "t2", deriv: "1/(x*y1)"})
		},
		constants:   []string{"y1^3 - x", "(y1^4 - y1*x)/y1", "t2*(y1^3 - x - 1)"},
		nonconstant: []string{"y1", "y1^2", "t2", "y1^2*t2 + x"},
	},
	{
		name: "nested radical",
		field: func(t *testing.T) *DifferentialField {
			return tower8rv3v(t, towerStep8rv3v{name: "y1", relation: "x + 1", degree: 2}, towerStep8rv3v{name: "y2", relation: "1 + y1", degree: 2})
		},
		constants:   []string{"y2^2 - y1", "y2^4 - 2*y2^2 - x", "(y2^2 - 1)/y1"},
		nonconstant: []string{"y2", "y1*y2", "y2/y1"},
	},
	{
		name: "rational radicand",
		field: func(t *testing.T) *DifferentialField {
			return tower8rv3v(t, towerStep8rv3v{name: "y3", relation: "(x^2 - 1)/x^2", degree: 2}, towerStep8rv3v{name: "t4", deriv: "1/(x*y3)"})
		},
		constants:   []string{"y3^2 + 1/x^2", "x^2*y3^2 - x^2"},
		nonconstant: []string{"y3", "x*y3", "t4*y3"},
	},
	{
		// The first point is x = 2/3, a pole of the radicand: that point is skipped, the second decides.
		name: "pole of the radicand at the first point",
		field: func(t *testing.T) *DifferentialField {
			return tower8rv3v(t, towerStep8rv3v{name: "y1", relation: "(x^2 - 1)/(3*x - 2)", degree: 2})
		},
		constants:   []string{"y1^2*(3*x - 2)/(x^2 - 1)"},
		nonconstant: []string{"y1", "x*y1"},
	},
	{
		name: "algebraic constant and algebraic function",
		field: func(t *testing.T) *DifferentialField {
			return tower8rv3v(t, towerStep8rv3v{name: "c", constant: "c^2 - 2"}, towerStep8rv3v{name: "y1", relation: "x + c", degree: 2}, towerStep8rv3v{name: "t2", deriv: "c/(x*y1)"})
		},
		constants:   []string{"c", "y1^2 - x", "c^3/(y1^2 - x)", "(y1^2 - x)^2*t2/t2", "y1^4 - x^2 - 2*c*x"},
		nonconstant: []string{"y1", "c*y1", "t2", "c*t2 + y1"},
	},
	{
		name: "parameter in the radicand",
		field: func(t *testing.T) *DifferentialField {
			return tower8rv3v(t, towerStep8rv3v{name: "y1", relation: "a + b*x", degree: 2}, towerStep8rv3v{name: "t2", deriv: "b/(x*y1)"})
		},
		constants:   []string{"a", "a/b", "y1^2 - b*x", "(y1^2 - a)/x", "a*t2/(b*t2)"},
		nonconstant: []string{"y1", "a*y1", "t2/b", "(y1 - a)/(y1 + a)"},
	},
}

// exactlyConstant8rv3v is the exact test of IsConstantUnderFieldDerivation without the point proof.
func exactlyConstant8rv3v(t *testing.T, f *RationalFunc, field *DifferentialField) bool {
	t.Helper()
	reduced, err := ReduceRationalFuncModuloField(f, field)
	if err != nil {
		t.Fatalf("reducing %v: %v", f, err)
	}
	df := field.DerivOp.DerivRationalFunc(reduced)
	if df == nil || df.IsZero() {
		return true
	}
	if df, err = ReduceRationalFuncModuloField(df, field); err != nil {
		t.Fatalf("reducing D(%v): %v", f, err)
	}
	return IsZeroInField(df, field)
}

func TestAlgebraicTowerPointProof8rv3v(t *testing.T) {
	for _, tc := range towerCases8rv3v {
		t.Run(tc.name, func(t *testing.T) {
			field := tc.field(t)
			for _, text := range tc.constants {
				f := mustParseRational(t, text)
				// The helper sees the unreduced spelling here, and must still not call it nonconstant.
				if provesDerivativeNonzeroOverAlgebraicTower(f, field) {
					t.Errorf("%s is constant in the field, but D != 0 was claimed", text)
				}
				if !IsConstantUnderFieldDerivation(f, field) {
					t.Errorf("IsConstantUnderFieldDerivation(%s) = false, want true", text)
				}
			}
			for _, text := range tc.nonconstant {
				f := mustParseRational(t, text)
				if !provesDerivativeNonzeroOverAlgebraicTower(f, field) {
					t.Errorf("D(%s) != 0 was not proved", text)
				}
				if IsConstantUnderFieldDerivation(f, field) {
					t.Errorf("IsConstantUnderFieldDerivation(%s) = true, want false", text)
				}
			}
		})
	}
}

// Pseudo-random elements of every tower: a claim of the point proof must agree with the exact test.
func TestAlgebraicTowerPointProofAgreesWithExactTest8rv3v(t *testing.T) {
	const samplesPerTower = 25
	for _, tc := range towerCases8rv3v {
		t.Run(tc.name, func(t *testing.T) {
			field := tc.field(t)
			rng := rand.New(rand.NewSource(8))
			atoms := append(append([]string(nil), tc.constants...), tc.nonconstant[:min(3, len(tc.nonconstant))]...)
			pick := func() string { return fmt.Sprintf("(%s)", atoms[rng.Intn(len(atoms))]) }
			claimed := 0
			for i := 0; i < samplesPerTower; i++ {
				text := fmt.Sprintf("%s*%s + %d*%s", pick(), pick(), rng.Intn(7)-3, pick())
				f := mustParseRational(t, text)
				if f.IsZero() || !provesDerivativeNonzeroOverAlgebraicTower(f, field) {
					continue
				}
				claimed++
				if exactlyConstant8rv3v(t, f, field) {
					t.Fatalf("%s: D != 0 was claimed, the exact test says constant", text)
				}
			}
			if claimed == 0 {
				t.Fatalf("the point proof decided none of %d samples", samplesPerTower)
			}
		})
	}
}

// A tower that breaks a hypothesis of the lemma is declined: the exact test then decides.
func TestAlgebraicTowerPointProofDeclines8rv3v(t *testing.T) {
	field := acscTower8rv3v(t)
	if provesDerivativeNonzeroOverAlgebraicTower(nil, field) || provesDerivativeNonzeroOverAlgebraicTower(rationalOne, nil) {
		t.Error("a nil element or field must be declined")
	}
	if plain := tower8rv3v(t, towerStep8rv3v{name: "t2", deriv: "1/x"}); provesDerivativeNonzeroOverAlgebraicTower(mustParseRational(t, "t2"), plain) {
		t.Error("a tower without algebraic generators belongs to the plain derivation test")
	}

	relation := func(name, constant, leading string) algebraicRelation {
		mod := NewPolyOverFieldMonomial(name, mustParseRational(t, leading), 2).Add(NewPolyOverFieldConst(mustParseRational(t, constant)))
		return algebraicRelation{name: name, mod: mod}
	}
	point := map[string]*big.Rat{"x": big.NewRat(2, 1)}
	for _, tc := range []struct {
		name      string
		relations []algebraicRelation
		want      bool
	}{
		{"monic, lower generator in a coefficient", []algebraicRelation{relation("y1", "-x - 1", "1"), relation("y2", "-1 - y1", "1")}, true},
		{"leading coefficient a unit at the point", []algebraicRelation{relation("y1", "-1", "x + 1")}, true},
		{"coefficient mentions a higher generator", []algebraicRelation{relation("y1", "-1 - y2", "1"), relation("y2", "-x", "1")}, false},
		{"denominator mentions a generator", []algebraicRelation{relation("y1", "-x", "1"), relation("y2", "-1/y1", "1")}, false},
		{"denominator vanishes at the point", []algebraicRelation{relation("y1", "-1/(x - 2)", "1")}, false},
		{"leading coefficient vanishes at the point", []algebraicRelation{relation("y1", "-1", "x - 2")}, false},
		{"leading coefficient mentions a generator", []algebraicRelation{relation("y1", "-x", "1"), relation("y2", "-1", "y1 + 1")}, false},
	} {
		if _, ok := specializeAlgebraicTower(tc.relations, point); ok != tc.want {
			t.Errorf("%s: ok = %v, want %v", tc.name, ok, tc.want)
		}
	}
}

// The caller adds reduced terms, so reduce must return the exact value and not a constant multiple of it.
func TestSpecializedTowerReduceIsExact8rv3v(t *testing.T) {
	relations, ok := algebraicTowerRelations(tower8rv3v(t,
		towerStep8rv3v{name: "y1", relation: "(x + 1)/7", degree: 2},
		towerStep8rv3v{name: "y2", relation: "y1/5 + x/2", degree: 3},
	))
	if !ok {
		t.Fatal("the tower was declined")
	}
	special, ok := specializeAlgebraicTower(relations, map[string]*big.Rat{"x": big.NewRat(2, 3)})
	if !ok {
		t.Fatal("the point was declined")
	}
	for _, tc := range []struct{ in, want string }{
		{"y1", "y1"},
		{"y1^2", "5/21"},
		{"2*y1^3 - y1", "-11/21*y1"},
		{"y2^3", "1/5*y1 + 1/3"},
		{"y1*y2^3 + y2^4", "1/21 + 1/3*y1 + 1/5*y1*y2 + 1/3*y2"},
	} {
		got, ok := special.reduce(mustParseRational(t, tc.in).Num)
		want := mustParseRational(t, tc.want)
		if !ok || !NewRationalFunc(got, polyOne).Sub(want).IsZero() {
			t.Errorf("reduce(%s) = %v, %v, want %s", tc.in, got, ok, tc.want)
		}
	}
	if got, ok := special.reduce(mustParseRational(t, "21*y1^2 - 5").Num); !ok || !got.IsZero() {
		t.Errorf("reduce(21*y1^2 - 5) = %v, %v, want 0", got, ok)
	}
}

// c1^2 = c2 and c2^2 = c3 are added below c3^2 = 2. The relation of c1 mentions a generator above it, which is
// outside the lemma: with c3 read as a transcendental at a rational point, c2^4 - 2 looks nonzero, and
// x*(c2^4 - 2) = 0 looks nonconstant.
func TestAlgebraicTowerPointProofDeclinesOutOfOrderRelations8rv3v(t *testing.T) {
	field := tower8rv3v(t,
		towerStep8rv3v{name: "c1", constant: "c1^2 - c2"},
		towerStep8rv3v{name: "c2", constant: "c2^2 - c3"},
		towerStep8rv3v{name: "c3", constant: "c3^2 - 2"},
		towerStep8rv3v{name: "y1", relation: "x + 1", degree: 2},
	)
	for _, text := range []string{"x*(c2^4 - 2)", "x*(c1^8 - 2)", "y1*(c1^4 - c3)", "x*(c3^2 - 2)"} {
		if provesDerivativeNonzeroOverAlgebraicTower(mustParseRational(t, text), field) {
			t.Errorf("%s = 0 was proved nonconstant", text)
		}
	}
}
