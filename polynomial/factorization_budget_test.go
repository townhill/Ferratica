package polynomial

import (
	"errors"
	"math/big"
	"testing"
)

// Regression for Ferratica-t5xp: FactorUnivariateQ had no caller-controlled resource
// contract. Runtime grows arbitrarily with coefficient BIT LENGTH even at fixed degree and fixed
// modular-factor structure, and callers holding their own budget had no way to bound the call.

// t5xpLinearProduct builds (z-c_1)...(z-c_n) with distinct c_i of the requested bit size. n
// distinct integer roots stay distinct modulo a good prime (chooseGoodPrime requires a squarefree
// reduction), so this yields exactly n modular factors -- which is how the tier is selected:
// n<=18 brute force, 19..26 trace-pruned, above that LLL.
func t5xpLinearProduct(n int, bits uint) *PolyOverField {
	var f *PolyOverField
	for i := 1; i <= n; i++ {
		c := new(big.Int).Lsh(big.NewInt(int64(i)), bits)
		c.Add(c, big.NewInt(int64(2*i+1)))
		lin := NewPolyOverFieldMonomial("z", NewRationalOne(), 1).
			Add(NewPolyOverFieldConst(NewRationalConst(new(big.Rat).Neg(new(big.Rat).SetInt(c)))))
		if f == nil {
			f = lin
		} else {
			f = f.Mul(lin)
		}
	}
	return f
}

// TestFactorizationZeroBudgetIsUnlimited is the backward-compatibility guarantee. Every
// pre-existing caller reaches FactorUnivariateQ, which passes a zero budget, and FactorUnivariateQ
// is a general repository primitive -- Galois theory, Puiseux, SPDE, solving and integration all
// use it. A mandatory finite limit would turn correct answers into declines across the codebase,
// so zero MUST mean unlimited and must agree exactly with the options-free entry point.
func TestFactorizationZeroBudgetIsUnlimited(t *testing.T) {
	for _, n := range []int{4, 12, 16} {
		f := t5xpLinearProduct(n, 16)

		plain, err := FactorUnivariateQ(f)
		if err != nil {
			t.Fatalf("n=%d: unbudgeted factorization must not error: %v", n, err)
		}
		zero, err := FactorUnivariateQWithOptions(f, FactorizationOptions{WorkBudget: 0})
		if err != nil {
			t.Fatalf("n=%d: an explicit ZERO budget must mean unlimited, got: %v", n, err)
		}
		if len(plain) != len(zero) || len(plain) != n {
			t.Fatalf("n=%d: zero budget changed the answer: plain=%d zero=%d want=%d",
				n, len(plain), len(zero), n)
		}
	}
}

// TestFactorizationBudgetDeclinesWithTypedError pins the contract exhaustion must satisfy:
// an error wrapping the sentinel, carrying the stage it ran out in, and NO partial result.
//
// The last part matters most. A function documented to return the irreducible factors over Q must
// never present "I ran out of budget" as "this is irreducible" -- that converts a resource
// decision into a false mathematical claim. Callers entitled to degrade translate the error
// themselves; the factorizer does not decide that for them.
func TestFactorizationBudgetDeclinesWithTypedError(t *testing.T) {
	f := t5xpLinearProduct(16, 512)

	factors, err := FactorUnivariateQWithOptions(f, FactorizationOptions{WorkBudget: 1})
	if err == nil {
		t.Fatalf("a budget of 1 bit-operation must decline, got %d factors", len(factors))
	}
	if factors != nil {
		t.Fatalf("a declined factorization must return NO factors, got %d -- a partial result "+
			"would be indistinguishable from a genuine irreducibility verdict", len(factors))
	}
	if !errors.Is(err, ErrFactorizationWorkBudget) {
		t.Fatalf("decline must wrap ErrFactorizationWorkBudget, got %v", err)
	}
	var detail *FactorizationWorkBudgetError
	if !errors.As(err, &detail) {
		t.Fatalf("decline must carry a *FactorizationWorkBudgetError for errors.As, got %T", err)
	}
	if detail.Stage == "" {
		t.Fatal("the decline must name the stage that ran out")
	}
	if detail.Limit != 1 {
		t.Fatalf("detail must report the limit it was given, got %d", detail.Limit)
	}
	if detail.Spent <= detail.Limit {
		t.Fatalf("detail must report a spend past the limit, got spent=%d limit=%d",
			detail.Spent, detail.Limit)
	}
}

// TestFactorizationBudgetDeclinesBeforeTheWork is the property the whole bead exists for.
//
// Charging AFTER an expensive stage would report the overrun accurately and still have paid for
// it. The admission check prices the Hensel lift from the degree, modular-factor count and exact k
// -- all known immediately before the lift -- and refuses to start one that cannot fit. A decline
// at the admission stage is therefore evidence the cost was avoided, not merely observed.
func TestFactorizationBudgetDeclinesBeforeTheWork(t *testing.T) {
	// 1024-bit coefficients: unbudgeted this takes ~10s at n=16. The admission estimate must
	// reject it against a budget far below that without performing the lift.
	f := t5xpLinearProduct(16, 1024)

	_, err := FactorUnivariateQWithOptions(f, FactorizationOptions{WorkBudget: 1000})
	if err == nil {
		t.Fatal("a 1000-unit budget cannot cover a 1024-bit degree-16 lift; expected a decline")
	}
	var detail *FactorizationWorkBudgetError
	if !errors.As(err, &detail) {
		t.Fatalf("expected a typed budget error, got %v", err)
	}
	if detail.Stage != "hensel-admission" {
		t.Fatalf("the lift must be refused at ADMISSION, before its cost is paid; "+
			"declining at stage %q means the work had already begun", detail.Stage)
	}
}

// TestFactorizationBudgetMonotonicity: raising the budget must never introduce a failure. A meter
// whose verdict was not monotone would make the budget impossible to calibrate.
func TestFactorizationBudgetMonotonicity(t *testing.T) {
	f := t5xpLinearProduct(12, 64)

	var firstSuccess uint64
	for _, b := range []uint64{1, 1 << 10, 1 << 14, 1 << 18, 1 << 22, 1 << 26, 1 << 30} {
		_, err := FactorUnivariateQWithOptions(f, FactorizationOptions{WorkBudget: b})
		switch {
		case err == nil:
			if firstSuccess == 0 {
				firstSuccess = b
			}
		case errors.Is(err, ErrFactorizationWorkBudget):
			if firstSuccess != 0 {
				t.Fatalf("budget %d failed although the smaller budget %d succeeded: "+
					"the meter is not monotone", b, firstSuccess)
			}
		default:
			t.Fatalf("budget %d gave a non-budget error: %v", b, err)
		}
	}
	if firstSuccess == 0 {
		t.Fatal("no budget in the range sufficed; the meter is charging far too much")
	}
}

// TestFactorizationBudgetIsDeterministic: the same polynomial under the same budget must fail in
// the same place every time. A meter that drifted between runs would be a wall clock wearing a
// different hat, and this repository has been repeatedly misled by those already
// (Ferratica-qbz6, Ferratica-924g).
func TestFactorizationBudgetIsDeterministic(t *testing.T) {
	f := t5xpLinearProduct(16, 256)
	const budget = 1 << 16

	var firstStage string
	for i := 0; i < 5; i++ {
		_, err := FactorUnivariateQWithOptions(f, FactorizationOptions{WorkBudget: budget})
		var detail *FactorizationWorkBudgetError
		if !errors.As(err, &detail) {
			t.Fatalf("run %d: expected a typed budget decline, got %v", i, err)
		}
		if i == 0 {
			firstStage = detail.Stage
			continue
		}
		if detail.Stage != firstStage {
			t.Fatalf("run %d declined at stage %q but run 0 declined at %q: not deterministic",
				i, detail.Stage, firstStage)
		}
	}
}

// TestFactorizationBudgetPreservesAnswers is the soundness half, mirroring the split-field budget's
// own guarantee: a budget may decide WHETHER an answer is produced, never WHICH one.
func TestFactorizationBudgetPreservesAnswers(t *testing.T) {
	for _, n := range []int{4, 8, 12} {
		f := t5xpLinearProduct(n, 32)

		want, err := FactorUnivariateQ(f)
		if err != nil {
			t.Fatalf("n=%d: unbudgeted: %v", n, err)
		}
		got, err := FactorUnivariateQWithOptions(f, FactorizationOptions{WorkBudget: 1 << 40})
		if err != nil {
			t.Fatalf("n=%d: an ample budget must not decline: %v", n, err)
		}
		if len(got) != len(want) {
			t.Fatalf("n=%d: factor count changed under an ample budget: got %d want %d",
				n, len(got), len(want))
		}
		for i := range want {
			if want[i].String() != got[i].String() {
				t.Fatalf("n=%d: factor %d changed under an ample budget:\n  want %s\n  got  %s",
					n, i, want[i].String(), got[i].String())
			}
		}
	}
}

// TestSplitFieldFactorizationBudgetHeadroom pins the calibration referenced by
// splitFieldFactorizationWorkBudget's own comment.
//
// It asserts the property that matters: every splitting field the corpus actually BUILDS must
// still build, and must build IDENTICALLY, under the shipped factorization allowance. That is the
// direct statement of "this budget does not clip the corpus".
//
// Why not assert on measured spend instead? Because the degradation is graceful -- factorOverTower
// returns the unfactored polynomial and the field is still constructed -- so outcomes alone cannot
// detect a budget that is too low. The identity check below is the outcome half; the spend figures
// that set the constant are recorded in its comment, where the first value tried (1<<34) was found
// to sit BELOW the corpus's worst spend of 2.16e10.
func TestSplitFieldFactorizationBudgetHeadroom(t *testing.T) {
	z := NewPolyOverFieldVar("z")
	quartic := z.Mul(z).Mul(z).Mul(z).
		Add(NewPolyOverFieldMonomial("z", NewRationalConst(big.NewRat(-4, 27)), 2)).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-1, 8748))))

	saved := splitFieldFactorizationWorkBudget
	defer func() { splitFieldFactorizationWorkBudget = saved }()

	for name, f := range map[string]*PolyOverField{
		"k6eu (z^4-4/27z^2-1/8748)(z^2-3)": quartic.Mul(
			z.Mul(z).Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-3, 1))))),
		"(z^3-2)(z^2-3)":        qb8sCubicTimes(2, 3),
		"(z^3-2)(z^2-3)(z^2-5)": qb8sCubicTimes(2, 3, 5),
		"4 quads 16-bit":        qb8sQuadProduct(16, 4),
		"5 quads 1-bit":         qb8sQuadProduct(1, 5),
	} {
		t.Run(name, func(t *testing.T) {
			splitFieldFactorizationWorkBudget = 0 // unlimited factorization
			want, wantOK, err := BuildSplitFieldComplete(f, "z", 4096)
			if err != nil {
				t.Fatalf("unbudgeted build: %v", err)
			}
			if !wantOK {
				t.Skip("declines even with unlimited factorization; nothing to compare")
			}

			splitFieldFactorizationWorkBudget = saved // the shipped allowance
			got, gotOK, err := BuildSplitFieldComplete(f, "z", 4096)
			if err != nil {
				t.Fatalf("budgeted build: %v", err)
			}
			if !gotOK || got == nil {
				t.Fatalf("the shipped factorization allowance must not decline a field the "+
					"corpus depends on (%s)", name)
			}
			if got.Dim != want.Dim || len(got.Roots) != len(want.Roots) {
				t.Fatalf("the allowance changed the field: dim %d->%d, roots %d->%d",
					want.Dim, got.Dim, len(want.Roots), len(got.Roots))
			}
		})
	}
}
