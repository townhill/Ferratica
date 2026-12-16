package polynomial

import (
	"testing"

	"ferratica/parser"
)

// Regression (Ferratica-y1od / 8ic4, 2026-07-19 attempt): Squarefree over a
// parametric coefficient field must return a decomposition that multiplies back to its
// input exactly. During the second y1od landing attempt, the GCD ordering swap without
// explicit constant branches made constant-vs-polynomial gcds spin to the recursion
// depth cap and silently return 1, which collapsed Content() of parametric polynomials
// and made Squarefree return {content 1, factors[2] = 16*(a^2-b^2)} for
// 16*(a^2-b^2)^2 — reassembling to 16× the input. Downstream that emitted a 4×-wrong
// parametric discriminant sqrt, factored Rothstein-Trager resultants with wrong roots,
// and corrupted x/((a^2+x^2)*(b^2+x^2)) into a wrong (verification-rejected) log form.
// The swap itself is currently REVERTED (see the y1od override note in
// polyMVGCDWithContext for the full failure map); this invariant must hold under ANY
// future GCD semantics.
func TestSquarefreeParametricConsistency(t *testing.T) {
	src, mainVar := "16*a^4-32*b^2*a^2+16*b^4", "a"
	p, errs := parser.Parse(src)
	if len(errs) > 0 || p == nil {
		t.Fatalf("parse: %v", errs)
	}
	fb := NewFieldBuilder("x")
	rf, err := fb.BuildNormalized(p)
	if err != nil {
		t.Fatal(err)
	}
	pof := PolyMVToPolyOverField(rf.Num, mainVar)
	factors, err := Squarefree(pof)
	if err != nil {
		t.Fatal(err)
	}
	prod := NewPolyOverFieldConst(rationalOne)
	for i, f := range factors {
		if f == nil {
			continue
		}
		if i == 0 {
			prod = prod.Mul(f)
			continue
		}
		for k := 0; k < i; k++ {
			prod = prod.Mul(f)
		}
	}
	if !prod.Sub(pof).IsZero() {
		t.Fatalf("Squarefree(%s) inconsistent: content=%s reassembles to %s", src, factors[0], prod)
	}
}

// nthRootPolyOverFieldIfPerfectPower must never return a root that does not reproduce
// its input: the reconstruction trusts the squarefree content/factor bookkeeping, and
// when that bookkeeping drifted (see TestSquarefreeParametricConsistency) a 4×-wrong
// discriminant sqrt shipped as fact. The root^degree == p soundness gate declines
// instead. This pins the gate on a parametric perfect square that must SUCCEED and on
// a non-square that must decline.
func TestPerfectRootSoundnessGate(t *testing.T) {
	build := func(src, mainVar string) *PolyOverField {
		p, errs := parser.Parse(src)
		if len(errs) > 0 || p == nil {
			t.Fatalf("parse %q: %v", src, errs)
		}
		fb := NewFieldBuilder("x")
		rf, err := fb.BuildNormalized(p)
		if err != nil {
			t.Fatalf("build %q: %v", src, err)
		}
		return PolyMVToPolyOverField(rf.Num, mainVar)
	}

	// Perfect square: root must verify and square back exactly.
	square := build("16*a^4-32*b^2*a^2+16*b^4", "a")
	root, ok, err := nthRootPolyOverFieldIfPerfectPower(square, 2)
	if err != nil || !ok || root == nil {
		t.Fatalf("perfect square not recovered: ok=%v err=%v", ok, err)
	}
	if !root.Mul(root).Sub(square).IsZero() {
		t.Fatalf("recovered root does not square to input: root=%s", root)
	}

	// Non-square (extra irreducible factor): must decline, never emit a wrong root.
	nonSquare := build("(2*a^2-1)*(a^2-b^2)^2", "a")
	if r2, ok2, _ := nthRootPolyOverFieldIfPerfectPower(nonSquare, 2); ok2 {
		if !r2.Mul(r2).Sub(nonSquare).IsZero() {
			t.Fatalf("non-square accepted with wrong root %s", r2)
		}
	}
}
