package polynomial

import "math/big"

// CASSimplifyOptions controls exact algebraic simplification passes for CAS-facing
// polynomial/rational normalization.
//
// All passes preserve mathematical equivalence exactly.
type CASSimplifyOptions struct {
	// CancelCommonFactors applies exact gcd cancellation on rational numerator/denominator.
	CancelCommonFactors bool
	// NormalizeContent cancels common polynomial content between numerator and denominator.
	NormalizeContent bool
	// NormalizeMonic scales by constant units to make the denominator monic when possible.
	NormalizeMonic bool
	// NormalizeRepeatedFactors canonicalizes unit/sign choices via repeated/radical decomposition.
	NormalizeRepeatedFactors bool
	// NormalizeSign enforces a positive denominator sign.
	NormalizeSign bool
}

// SignContentCanonicalForm captures a deterministic sign/content decomposition.
// It satisfies:
//   - p = Content * Primitive
//   - Primitive has non-negative leading sign (when non-zero)
//   - MonicPrimitive is Primitive scaled to leading coefficient 1 when possible
type SignContentCanonicalForm struct {
	Content        *PolyMV
	Primitive      *PolyMV
	MonicPrimitive *PolyMV
}

// RepeatedFactorDecomposition stores p = Repeated * Radical where Repeated
// carries multiplicity correction and Radical is squarefree-style remainder.
type RepeatedFactorDecomposition struct {
	Repeated *PolyMV
	Radical  *PolyMV
}

// DefaultCASSimplifyOptions returns the default exact simplification policy.
func DefaultCASSimplifyOptions() CASSimplifyOptions {
	return CASSimplifyOptions{
		CancelCommonFactors:      true,
		NormalizeContent:         true,
		NormalizeMonic:           true,
		NormalizeRepeatedFactors: true,
		NormalizeSign:            true,
	}
}

func resolveCASSimplifyOptions(opts *CASSimplifyOptions) CASSimplifyOptions {
	if opts == nil {
		return DefaultCASSimplifyOptions()
	}
	return *opts
}

// CanonicalizeSignAndContent computes a deterministic decomposition of p into
// content/sign and primitive/monic parts.
func CanonicalizeSignAndContent(p *PolyMV) *SignContentCanonicalForm {
	if p == nil {
		return nil
	}
	if p.IsZero() {
		return &SignContentCanonicalForm{
			Content:        polyZero,
			Primitive:      polyZero,
			MonicPrimitive: polyZero,
		}
	}

	content := p.Content()
	if content == nil || content.IsZero() {
		content = polyOne
	}
	primitive, err := PolyMVExactDiv(p, content)
	if err != nil || primitive == nil || primitive.IsZero() {
		// Defensive fallback: keep semantics exact even if exact division fails.
		content = polyOne
		primitive = p
	}

	// Deterministic sign: keep primitive with non-negative leading sign.
	if primitive.Sign() < 0 {
		primitive = primitive.Neg()
		content = content.Neg()
	}

	monicPrimitive := primitive
	lc := primitive.LeadingCoeff()
	if lc != nil && lc.IsConstant() && lc.Const != nil && lc.Const.Sign() != 0 {
		if lc.Const.Cmp(big.NewRat(1, 1)) != 0 {
			inv := new(big.Rat).Inv(new(big.Rat).Set(lc.Const))
			monicPrimitive = primitive.Mul(NewPolyConst(inv))
		}
	}
	if monicPrimitive.Sign() < 0 {
		monicPrimitive = monicPrimitive.Neg()
	}

	return &SignContentCanonicalForm{
		Content:        content,
		Primitive:      primitive,
		MonicPrimitive: monicPrimitive,
	}
}

func normalizeRepeatedFactorUnit(p *PolyMV) *PolyMV {
	dec, ok := ExtractRepeatedFactors(p)
	if !ok || dec == nil || dec.Repeated == nil || dec.Radical == nil {
		return p
	}
	return dec.Repeated.Mul(dec.Radical)
}

// ExtractRepeatedFactors returns a multiplicity-aware decomposition p = g*r.
// The sign/unit is canonicalized deterministically (non-negative repeated sign).
func ExtractRepeatedFactors(p *PolyMV) (*RepeatedFactorDecomposition, bool) {
	if p == nil || p.IsZero() {
		return nil, false
	}
	repeated, radical, ok := repeatedPartAndRadical(p)
	if !ok || repeated == nil || radical == nil {
		return nil, false
	}
	return &RepeatedFactorDecomposition{
		Repeated: repeated,
		Radical:  radical,
	}, true
}

func normalizeRationalContent(num, den *PolyMV) (*PolyMV, *PolyMV) {
	if num == nil || den == nil || num.IsZero() || den.IsZero() {
		return num, den
	}
	numCanon := CanonicalizeSignAndContent(num)
	denCanon := CanonicalizeSignAndContent(den)
	if numCanon == nil || denCanon == nil {
		return num, den
	}
	numContent := numCanon.Content
	denContent := denCanon.Content
	if numContent == nil || denContent == nil || numContent.IsZero() || denContent.IsZero() {
		return num, den
	}
	// Rebuild from canonical sign/content decomposition for deterministic behavior.
	num = numCanon.Content.Mul(numCanon.Primitive)
	den = denCanon.Content.Mul(denCanon.Primitive)
	g := PolyMVGCD(numContent, denContent)
	if g == nil || g.IsZero() || g.IsOne() {
		return num, den
	}
	qNum, errNum := PolyMVExactDiv(num, g)
	qDen, errDen := PolyMVExactDiv(den, g)
	if errNum != nil || errDen != nil || qNum == nil || qDen == nil {
		return num, den
	}
	return qNum, qDen
}

func normalizeRationalMonic(num, den *PolyMV) (*PolyMV, *PolyMV) {
	if num == nil || den == nil || den.IsZero() {
		return num, den
	}
	lc := den.LeadingCoeff()
	if lc == nil || !lc.IsConstant() || lc.Const == nil || lc.Const.Sign() == 0 {
		return num, den
	}
	if lc.Const.Cmp(big.NewRat(1, 1)) == 0 {
		return num, den
	}
	inv := new(big.Rat).Inv(new(big.Rat).Set(lc.Const))
	scale := NewPolyConst(inv)
	return num.Mul(scale), den.Mul(scale)
}

type casSimplifyTraceFn func(stage, description string, rf *RationalFunc)

func simplifyCASRationalPipeline(r *RationalFunc, o CASSimplifyOptions, trace casSimplifyTraceFn) *RationalFunc {
	if r == nil {
		return nil
	}
	if r.IsZero() {
		return rationalZero
	}

	num := r.Num
	den := r.Den
	if den == nil || den.IsZero() {
		panic("SimplifyCASRational: zero denominator")
	}
	emit := func(stage, description string) {
		if trace == nil {
			return
		}
		if num == nil || num.IsZero() {
			trace(stage, description, rationalZero)
			return
		}
		trace(stage, description, &RationalFunc{Num: num, Den: den})
	}

	// The pipeline also runs on antiderivative pieces (Post-Integrate), so the input is not named
	// an integrand (steps-mode spec F6, Ferratica-ducgu).
	emit("Input", "Rational function entering the pipeline")

	if o.NormalizeRepeatedFactors {
		num = normalizeRepeatedFactorUnit(num)
		den = normalizeRepeatedFactorUnit(den)
		emit("Repeated Factors", "Canonicalized repeated/radical unit choices")
	}
	if o.NormalizeContent {
		num, den = normalizeRationalContent(num, den)
		emit("Content", "Canceled common polynomial content")
	}
	if o.NormalizeMonic {
		num, den = normalizeRationalMonic(num, den)
		emit("Monic", "Scaled by constant unit to monic denominator when possible")
	}
	if o.NormalizeSign && den.Sign() < 0 {
		num = num.Neg()
		den = den.Neg()
		emit("Sign", "Normalized denominator sign to positive")
	}

	var out *RationalFunc
	if o.CancelCommonFactors {
		out = NewRationalFunc(num, den)
		// NewRationalFunc may normalize by clearing rational coefficient gcds, which can
		// make the denominator non-monic again (e.g. (-1/2)/(x^2+1) -> -1/(2*x^2+2)).
		// Re-apply monic/sign normalization after cancellation for stable CAS display.
		if out != nil && !out.IsZero() {
			numOut, denOut := out.Num, out.Den
			if o.NormalizeMonic {
				numOut, denOut = normalizeRationalMonic(numOut, denOut)
			}
			if o.NormalizeSign && denOut != nil && denOut.Sign() < 0 {
				numOut = numOut.Neg()
				denOut = denOut.Neg()
			}
			if numOut == nil || numOut.IsZero() {
				out = rationalZero
			} else {
				out = &RationalFunc{Num: numOut, Den: denOut}
			}
		}
		if trace != nil {
			trace("Cancellation", "Applied exact gcd cancellation", out)
		}
		if trace != nil {
			trace("Output", "Final CAS-simplified rational", out)
		}
		return out
	}
	if num == nil || num.IsZero() {
		out = rationalZero
		if trace != nil {
			trace("Output", "Final CAS-simplified rational", out)
		}
		return out
	}
	out = &RationalFunc{Num: num, Den: den}
	if trace != nil {
		trace("Output", "Final CAS-simplified rational", out)
	}
	return out
}

// SimplifyCASRational applies an exact, deterministic simplification pipeline to r.
func SimplifyCASRational(r *RationalFunc, opts *CASSimplifyOptions) *RationalFunc {
	o := resolveCASSimplifyOptions(opts)
	return simplifyCASRationalPipeline(r, o, nil)
}

// SimplifyCASRationalWithTracer runs the CAS simplification pipeline and emits
// stage-wise trace output when a tracer is provided.
func SimplifyCASRationalWithTracer(r *RationalFunc, opts *CASSimplifyOptions, tracer Tracer, sectionTitle string) *RationalFunc {
	if tracer == nil {
		return SimplifyCASRational(r, opts)
	}
	if sectionTitle == "" {
		sectionTitle = "CAS Simplification Pipeline"
	}
	type stageStep struct{ stage, description, formula string }
	var steps []stageStep
	o := resolveCASSimplifyOptions(opts)
	out := simplifyCASRationalPipeline(r, o, func(stage, description string, rf *RationalFunc) {
		formula := ""
		if rf != nil {
			formula = rf.String()
		}
		steps = append(steps, stageStep{stage, description, formula})
	})
	// Below trace=debug a stage that left the function unchanged is not printed: "→ x*t1" five
	// times over is noise, not a step (steps-mode spec F9, Ferratica-ducgu). The input stays,
	// since on the Post-Integrate pipeline it is the rational part of the antiderivative, and a
	// pipeline with no input (a zero function) is not printed at all.
	if !traceDebugLevel(tracer) {
		if len(steps) == 0 {
			return out
		}
		kept := steps[:1:1]
		changed := false
		last := steps[0].formula
		for _, st := range steps[1:] {
			switch {
			case st.stage == "Output":
				if changed {
					kept = append(kept, st)
				}
			case st.formula != last:
				kept = append(kept, st)
				changed = true
			}
			last = st.formula
		}
		if !changed {
			kept = append(kept, stageStep{"Output", "Unchanged by every stage", ""})
		}
		steps = kept
	}
	tracer.PushSection(sectionTitle)
	defer tracer.PopSection()
	tracer.AddStep("Stage Order", "repeated factors -> content -> monic -> sign -> cancellation", "")
	for _, st := range steps {
		tracer.AddStep(st.stage, st.description, st.formula)
	}
	return out
}

// SimplifyCASPolynomial applies the same exact simplification policy to a
// polynomial by viewing it as p/1.
func SimplifyCASPolynomial(p *PolyMV, opts *CASSimplifyOptions) *PolyMV {
	if p == nil {
		return nil
	}
	if p.IsZero() {
		return polyZero
	}
	r := SimplifyCASRational(&RationalFunc{Num: p, Den: newPolyOneDetached()}, opts)
	if r == nil || r.Num == nil || r.Num.IsZero() {
		return polyZero
	}
	if r.Den == nil || r.Den.IsZero() {
		panic("SimplifyCASPolynomial: invalid denominator")
	}
	if r.Den.IsOne() {
		return r.Num
	}
	// Keep exact polynomial semantics whenever denominator stays constant.
	if r.Den.IsConstant() && r.Den.Const != nil && r.Den.Const.Sign() != 0 {
		inv := new(big.Rat).Inv(new(big.Rat).Set(r.Den.Const))
		return r.Num.Mul(NewPolyConst(inv))
	}
	// Non-constant denominator should not happen for p/1, but return original defensively.
	return p
}
