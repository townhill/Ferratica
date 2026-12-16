package polynomial

import (
	"math/big"
	"testing"

	"ferratica/parser"
)

// Ferratica-razx0: the structure-theorem constant-combination solver proves "no
// constant solution" at one rational specialization of the free constants instead of running
// the exact elimination over Q(params). Only a point of full augmented rank is a certificate.
func TestConstantCombinationRefutedBySpecialization(t *testing.T) {
	rf := func(name string) *RationalFunc { return NewRationalFunc(NewPolyVar(name), polyOne) }
	a, b, x := rf("a"), rf("b"), rf("x")
	one, zero := rationalOne, rationalZero
	constOnly := func(v string) bool { return v != "x" }
	build := func(rows [][]*RationalFunc) *RFMatrix {
		m := NewRFMatrix(len(rows), len(rows[0]))
		for i, r := range rows {
			for j, e := range r {
				m.Set(i, j, e)
			}
		}
		return m
	}
	field := NewDifferentialField("x")

	t.Run("inconsistent parametric system of full column rank is refuted", func(t *testing.T) {
		aug := build([][]*RationalFunc{{a, zero, one}, {zero, b, one}, {zero, zero, one}})
		if !constantCombinationRefutedBySpecialization(aug, field, constOnly) {
			t.Fatal("expected the inconsistent system over Q(a,b) to be refuted")
		}
	})
	t.Run("consistent parametric system is not refuted", func(t *testing.T) {
		aug := build([][]*RationalFunc{{a, zero, a}, {zero, b, b}, {zero, zero, zero}})
		if constantCombinationRefutedBySpecialization(aug, field, constOnly) {
			t.Fatal("a consistent system must never be refuted")
		}
	})
	t.Run("rational entries are left to the exact elimination", func(t *testing.T) {
		aug := build([][]*RationalFunc{{one, zero, one}, {zero, one, one}, {zero, zero, one}})
		if constantCombinationRefutedBySpecialization(aug, field, constOnly) {
			t.Fatal("entries in Q decide nothing here; the exact elimination is cheap")
		}
	})
	t.Run("a non-constant variable disables the shortcut", func(t *testing.T) {
		aug := build([][]*RationalFunc{{x, zero, one}, {zero, b, one}, {zero, zero, one}})
		if constantCombinationRefutedBySpecialization(aug, field, constOnly) {
			t.Fatal("an entry in the base variable is not a K-system")
		}
	})
	t.Run("a dependent column does not block the certificate", func(t *testing.T) {
		// col1 = 2*col0, so A has rank 1 of 2 columns; the system is still inconsistent over K.
		two := NewRationalConst(big.NewRat(2, 1))
		aug := build([][]*RationalFunc{{a, a.Mul(two), one}, {b, b.Mul(two), one}, {one, two, zero}})
		if !constantCombinationRefutedBySpecialization(aug, field, constOnly) {
			t.Fatal("expected the rank-deficient inconsistent system to be refuted by the Fredholm certificate")
		}
	})
	t.Run("a consistent rank-deficient system is not refuted", func(t *testing.T) {
		two := NewRationalConst(big.NewRat(2, 1))
		aug := build([][]*RationalFunc{{a, a.Mul(two), a}, {b, b.Mul(two), b}, {one, two, one}})
		if constantCombinationRefutedBySpecialization(aug, field, constOnly) {
			t.Fatal("c = (1, 0) solves the system; it must not be refuted")
		}
	})
	t.Run("an unlucky point never certifies a consistent system", func(t *testing.T) {
		// a*c0 - 2*c0 = 1 has the solution c0 = 1/(a-2); the first point sets a = 2.
		two := NewRationalConst(big.NewRat(2, 1))
		aug := build([][]*RationalFunc{{a.Sub(two), one}})
		if constantCombinationRefutedBySpecialization(aug, field, constOnly) {
			t.Fatal("the specialization a = 2 is inconsistent, but the system over Q(a) is not")
		}
	})
	t.Run("an algebraic constant stays symbolic under its relation", func(t *testing.T) {
		// i^2 + 1 is zero in Q(i), so the first row reads (0, 0 | 1) and the system is inconsistent.
		iVar := NewPolyVar("i")
		minPoly := iVar.Mul(iVar).Add(NewPolyConst(big.NewRat(1, 1)))
		withI := NewDifferentialField("x")
		if err := withI.AddAlgebraicConstant(minPoly, "i", 0); err != nil {
			t.Fatalf("AddAlgebraicConstant: %v", err)
		}
		iSqPlusOne := NewRationalFunc(minPoly, polyOne)
		aug := build([][]*RationalFunc{{iSqPlusOne, zero, one}, {zero, b, one}})
		if !constantCombinationRefutedBySpecialization(aug, withI, constOnly) {
			t.Fatal("expected the system over Q(i)(b) to be refuted with i kept symbolic")
		}
		// Without the relation, i is a free symbol, (i^2+1) a nonzero pivot, and the system is consistent.
		if constantCombinationRefutedBySpecialization(aug, field, constOnly) {
			t.Fatal("over Q(i, b) with i free the same system is consistent and must not be refuted")
		}
	})
	t.Run("a tower generator among the entries disables the shortcut", func(t *testing.T) {
		withLog := NewDifferentialField("x")
		if err := withLog.AddLogExtension(x, "t1"); err != nil {
			t.Fatalf("AddLogExtension: %v", err)
		}
		t1 := rf("t1")
		aug := build([][]*RationalFunc{{t1, zero, one}, {zero, b, one}, {zero, zero, one}})
		if constantCombinationRefutedBySpecialization(aug, withLog, func(string) bool { return true }) {
			t.Fatal("a tower generator is not a free constant; the shortcut must decline")
		}
	})
	t.Run("fewer rows than columns decides nothing", func(t *testing.T) {
		aug := build([][]*RationalFunc{{a, b, one}})
		if constantCombinationRefutedBySpecialization(aug, field, constOnly) {
			t.Fatal("rank c+1 needs at least c+1 rows")
		}
	})
}

// A parametric log tower: the independent derivative of li(x) is refused without the
// elimination over Q(a,b), and a genuine constant combination is still found exactly.
func TestCheckPrimitiveDependencyParametricLogTower(t *testing.T) {
	fb := NewFieldBuilderWithParams("x", []string{"a", "b"})
	build := func(src string) *RationalFunc {
		expr, errs := parser.Parse(src)
		if len(errs) > 0 || expr == nil {
			t.Fatalf("parse %q: %v", src, errs)
		}
		rf, err := fb.Build(expr)
		if err != nil || rf == nil {
			t.Fatalf("build %q: %v", src, err)
		}
		return rf.Simplify()
	}
	build("log(a+b*x)")
	build("log(x)")
	if n := len(fb.Field.Extensions); n != 2 {
		t.Fatalf("expected two log extensions, got %d", n)
	}

	deps, err := CheckPrimitiveDependency(build("1/log(x)"), fb.Field)
	if err != nil {
		t.Fatalf("CheckPrimitiveDependency(1/log(x)): %v", err)
	}
	if len(deps) != 0 {
		t.Fatalf("D li(x) = 1/log(x) must be independent of the log derivatives, got %d deps", len(deps))
	}

	deps, err = CheckPrimitiveDependency(build("a*b/(a+b*x) + 3/x"), fb.Field)
	if err != nil {
		t.Fatalf("CheckPrimitiveDependency(a*D log(a+b*x) + 3*D log(x)): %v", err)
	}
	if len(deps) != 2 {
		t.Fatalf("expected a dependency on both logs, got %d deps", len(deps))
	}
}
