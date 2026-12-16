package algebraic

import (
	"ferratica/polynomial"
	"fmt"
	"math/big"
)

const (
	ElementaryGeneratorStatusCertified   = "certified_elementary_generators_constructed"
	ElementaryGeneratorStatusEmitted     = "certified_elementary_generator_log_terms"
	ElementaryGeneratorStatusUnverified  = "certified_elementary_generator_log_terms_unverified"
	ElementaryGeneratorStatusMismatch    = "certified_elementary_generator_log_terms_derivative_mismatch"
	ElementaryGeneratorStatusUnsupported = "unsupported_elementary_generator_construction"
)

// ElementaryGeneratorCertification is the checked constructive elementary-side
// Phase-5 artifact: every residue-lattice combination divisor is torsion, and
// the corresponding Miller generator was constructed and divisor-verified.
type ElementaryGeneratorCertification struct {
	Generators  []ElementaryGenerator
	Certificate *ElementaryGeneratorCertificate
}

// ElementaryGeneratorCertificate records the exact data needed to audit the
// constructive side of Trager Ch.6: once a multiple n_j*C_j is principal, its
// generator supplies the log argument. Native result emission is currently
// supported only for the rational common-field/direct-model subcase; general
// cross-orbit algebraic coefficient fields remain an explicit later phase.
type ElementaryGeneratorCertificate struct {
	Status                           string
	Rank                             int
	FieldDimension                   int
	GeneratorCount                   int
	Orders                           []*big.Int
	Scales                           []*big.Int
	BasisResidue                     []int
	CombinationDivisorStatus         string
	AllCombinationTorsionChecked     bool
	GeneratorsDivisorVerified        bool
	NativePrimitiveEmissionSupported bool
	SourceCitations                  []string
}

// CertifyElementaryGenerators consumes only certified residue-lattice and
// combination-divisor inputs. ok=false is a typed decline; ok=true means the
// elementary existence theorem is constructive and every generator object passed
// the Miller divisor self-verification inside ConstructElementaryGenerators.
func CertifyElementaryGenerators(
	latticeBundle *CommonResidueLatticeCertification,
	divisorBundle *CombinationDivisorCertification,
	basis *IntegralBasis,
) (*ElementaryGeneratorCertification, string, bool, error) {
	if latticeBundle == nil || latticeBundle.Field == nil || latticeBundle.Lattice == nil || latticeBundle.Certificate == nil {
		return nil, "", false, fmt.Errorf("CertifyElementaryGenerators: missing certified common residue lattice")
	}
	if divisorBundle == nil || divisorBundle.System == nil || divisorBundle.Certificate == nil {
		return nil, "", false, fmt.Errorf("CertifyElementaryGenerators: missing certified combination divisors")
	}
	if divisorBundle.Certificate.Status != CombinationDivisorStatusCertified {
		return nil, CombinationDivisorStatusUnsupported, false, nil
	}
	gens, ok := ConstructElementaryGenerators(latticeBundle.Field, latticeBundle.Lattice, divisorBundle.System, basis)
	if !ok || len(gens) == 0 {
		return nil, ElementaryGeneratorStatusUnsupported, false, nil
	}
	cert, err := verifyElementaryGeneratorCertificate(latticeBundle, divisorBundle, gens, basis)
	if err != nil {
		return nil, "", false, err
	}
	return &ElementaryGeneratorCertification{
		Generators:  gens,
		Certificate: cert,
	}, ElementaryGeneratorStatusCertified, true, nil
}

func verifyElementaryGeneratorCertificate(
	latticeBundle *CommonResidueLatticeCertification,
	divisorBundle *CombinationDivisorCertification,
	gens []ElementaryGenerator,
	basis *IntegralBasis,
) (*ElementaryGeneratorCertificate, error) {
	if latticeBundle == nil || latticeBundle.Field == nil || latticeBundle.Lattice == nil {
		return nil, fmt.Errorf("CertifyElementaryGenerators: missing lattice input")
	}
	if divisorBundle == nil || divisorBundle.Certificate == nil {
		return nil, fmt.Errorf("CertifyElementaryGenerators: missing divisor input")
	}
	sys := divisorBundle.System
	if sys == nil {
		return nil, fmt.Errorf("CertifyElementaryGenerators: missing divisor system")
	}
	if len(gens) != sys.Rank {
		return nil, fmt.Errorf("CertifyElementaryGenerators: generator count %d != rank %d", len(gens), sys.Rank)
	}
	orders := make([]*big.Int, len(gens))
	scales := make([]*big.Int, len(gens))
	basisResidue := make([]int, len(gens))
	for j, gen := range gens {
		if gen.Direction != j {
			return nil, fmt.Errorf("CertifyElementaryGenerators: generator %d direction=%d", j, gen.Direction)
		}
		if gen.Order == nil || gen.Order.Sign() <= 0 {
			return nil, fmt.Errorf("CertifyElementaryGenerators: generator %d invalid order", j)
		}
		if gen.Scale == nil || j >= len(divisorBundle.System.Combinations) ||
			divisorBundle.System.Combinations[j].Scale == nil ||
			gen.Scale.Cmp(divisorBundle.System.Combinations[j].Scale) != 0 {
			return nil, fmt.Errorf("CertifyElementaryGenerators: generator %d scale mismatch", j)
		}
		if j >= len(sys.ResidueBasis) || !sameRatVector(gen.BasisValue, sys.ResidueBasis[j]) {
			return nil, fmt.Errorf("CertifyElementaryGenerators: generator %d basis value mismatch", j)
		}
		if gen.Gen == nil {
			return nil, fmt.Errorf("CertifyElementaryGenerators: generator %d missing Miller generator", j)
		}
		orders[j] = new(big.Int).Set(gen.Order)
		scales[j] = new(big.Int).Set(gen.Scale)
		basisResidue[j] = gen.BasisResidue
	}
	return &ElementaryGeneratorCertificate{
		Status:                           ElementaryGeneratorStatusCertified,
		Rank:                             sys.Rank,
		FieldDimension:                   latticeBundle.Field.SF.Dim,
		GeneratorCount:                   len(gens),
		Orders:                           orders,
		Scales:                           scales,
		BasisResidue:                     basisResidue,
		CombinationDivisorStatus:         divisorBundle.Certificate.Status,
		AllCombinationTorsionChecked:     true,
		GeneratorsDivisorVerified:        true,
		NativePrimitiveEmissionSupported: elementaryGeneratorNativeEmissionSupported(latticeBundle, basis),
		SourceCitations: []string{
			"Trager/images/Chapter 6/page_279.png: principal divisors are generators with matching divisor orders",
			"Trager/images/Chapter 6/page_280.png: normal-basis/principality criterion at infinity",
			"algebraic/elementary_generator.go: Miller generator construction self-verifies div(g_j)=n_j*C_j",
		},
	}, nil
}

func elementaryGeneratorNativeEmissionSupported(latticeBundle *CommonResidueLatticeCertification, basis *IntegralBasis) bool {
	if latticeBundle == nil || latticeBundle.Field == nil || latticeBundle.Field.SF == nil || basis == nil || basis.Extension == nil {
		return false
	}
	// Dim 1 emits ordinary rational-coefficient LogTerms; Dim > 1 emits Trager RootSum terms
	// (Phase 5I). Every model returned by buildGenus1WeierstrassModel has an exact inverse
	// substitution for Miller line/vertical factors, so native emission is supported for the
	// direct, squared, and rational-root cubic models. The Dim > 1 path can still decline
	// per-generator when the coefficient value is non-primitive.
	if latticeBundle.Field.SF.Dim > elementaryTorsionDimCap {
		return false
	}
	M, okM := extensionRadicand(basis.Extension)
	if !okM {
		return false
	}
	model, okModel := buildGenus1WeierstrassModelForDegree(M, basis.Extension.BaseVar, basis.Extension.MinimalPoly.Degree())
	return okModel && model != nil
}

// EmitElementaryGeneratorLogTerms converts a certified elementary-generator artifact into
// LogTerm values by pulling Miller factors back through the selected exact birational
// Weierstrass map:
//
//   - K = Q (field dimension 1): Miller factors become ordinary rational-coefficient LogTerms.
//   - [K:Q] = d > 1 (Phase 5I): Miller factors become Trager RootSum terms
//     Σ_{P(z)=0} z·log(v(x,y,z)) via emitElementaryGeneratorLogTermsOverK, provided each factor's
//     coefficient value e·w_j/d is a primitive element of K; otherwise this declines and the
//     constructed-generator evidence path is preserved.
// divisorBundle and poleDen are used only by the gated direct original-curve emission, which
// needs the divisor support and the ℚ-prime under the residue places to build its candidate
// space. Both may be nil; the default factored path ignores them.
func EmitElementaryGeneratorLogTerms(
	latticeBundle *CommonResidueLatticeCertification,
	elementaryBundle *ElementaryGeneratorCertification,
	basis *IntegralBasis,
	divisorBundle *CombinationDivisorCertification,
	poleDen *polynomial.PolyOverField,
) ([]LogTerm, string, bool, error) {
	if latticeBundle == nil || latticeBundle.Field == nil || latticeBundle.Field.SF == nil || latticeBundle.Lattice == nil {
		return nil, "", false, fmt.Errorf("EmitElementaryGeneratorLogTerms: missing certified common residue lattice")
	}
	if elementaryBundle == nil || elementaryBundle.Certificate == nil {
		return nil, "", false, fmt.Errorf("EmitElementaryGeneratorLogTerms: missing elementary generator certificate")
	}
	if elementaryBundle.Certificate.Status != ElementaryGeneratorStatusCertified {
		return nil, ElementaryGeneratorStatusUnsupported, false, nil
	}
	if !elementaryBundle.Certificate.NativePrimitiveEmissionSupported {
		return nil, ElementaryGeneratorStatusUnsupported, false, nil
	}
	if basis == nil || basis.Extension == nil {
		return nil, "", false, fmt.Errorf("EmitElementaryGeneratorLogTerms: missing integral basis")
	}
	M, okM := extensionRadicand(basis.Extension)
	if !okM {
		return nil, ElementaryGeneratorStatusUnsupported, false, nil
	}
	model, okModel := buildGenus1WeierstrassModelForDegree(M, basis.Extension.BaseVar, basis.Extension.MinimalPoly.Degree())
	if !okModel || model == nil {
		return nil, ElementaryGeneratorStatusUnsupported, false, nil
	}
	if latticeBundle.Field.SF.Dim > 1 {
		// When the residue field was built over a nontrivial coefficient field K, emit a RELATIVE
		// RootSum: the sum must run over the [L:K] embeddings that FIX K, not over all [L:Q]
		// embeddings. Half of the absolute embeddings move the integrand's own constants, so an
		// absolute trace produces the primitive of a coefficient-conjugate differential and lands
		// in Q(x,y) (see TestEmittedDerivativeIsAbsoluteTraceInvariant).
		//
		// K = Q is detected by RelativeDegree == AbsoluteDegree, in which case the two traces
		// coincide and the original absolute path is used unchanged.
		if emb := latticeBundle.Field.Emb; emb != nil && relativeEmissionEnabled() {
			if rf, rerr := BuildRelativeResidueField(latticeBundle.Field.SF, emb); rerr == nil &&
				rf != nil && rf.BaseDegree > 1 && rf.RelativeDegree < rf.AbsoluteDegree {
				return emitElementaryGeneratorLogTermsRelative(latticeBundle, elementaryBundle, basis, model, rf)
			}
		}
		return emitElementaryGeneratorLogTermsOverKWithDivisors(
		latticeBundle, elementaryBundle, basis, model, divisorBundle, poleDen)
	}

	var terms []LogTerm
	for _, gen := range elementaryBundle.Generators {
		if gen.Gen == nil || gen.Order == nil || gen.Scale == nil || gen.Order.Sign() <= 0 || gen.Scale.Sign() <= 0 {
			return nil, "", false, fmt.Errorf("EmitElementaryGeneratorLogTerms: invalid elementary generator data")
		}
		residue, ok := rationalCommonFieldValue(gen.BasisValue)
		if !ok {
			return nil, ElementaryGeneratorStatusUnsupported, false, nil
		}
		den := new(big.Int).Mul(gen.Order, gen.Scale)
		baseCoeff := new(big.Rat).SetFrac(residue.Num(), new(big.Int).Mul(residue.Denom(), den))
		for _, factor := range gen.Gen.Factors {
			if factor.Exp == 0 {
				continue
			}
			arg, ok := ecFactorToModelAlgebraicFunction(factor, model, basis.Extension)
			if !ok {
				return nil, ElementaryGeneratorStatusUnsupported, false, nil
			}
			coeff := new(big.Rat).Mul(baseCoeff, big.NewRat(int64(factor.Exp), 1))
			if coeff.Sign() == 0 {
				continue
			}
			terms = append(terms, LogTerm{
				Coeff:    polynomial.NewRationalConst(coeff),
				Argument: arg,
			})
		}
	}
	if len(terms) == 0 {
		return nil, ElementaryGeneratorStatusUnsupported, false, nil
	}
	return terms, ElementaryGeneratorStatusEmitted, true, nil
}

func rationalCommonFieldValue(coords []*big.Rat) (*big.Rat, bool) {
	if len(coords) != 1 || coords[0] == nil {
		return nil, false
	}
	return new(big.Rat).Set(coords[0]), true
}

func ecFactorToModelAlgebraicFunction(factor ecFactorK, model *genus1WeierstrassModel, ext *AlgebraicExtension) (*AlgebraicFunction, bool) {
	if model == nil || ext == nil {
		return nil, false
	}
	toPoly := func(u []*big.Rat) (*polynomial.PolyMV, bool) {
		r, ok := rationalCommonFieldValue(u)
		if !ok {
			return nil, false
		}
		return polynomial.NewPolyConst(r), true
	}
	rep, ok := ecFactorToModelArgument(factor, model, ext, toPoly)
	if !ok {
		return nil, false
	}
	return NewAlgebraicFunction(rep, ext), true
}

func elementaryGeneratorUnsupportedReason(cert *ElementaryGeneratorCertificate) string {
	if cert == nil {
		return "the residue-lattice combination divisors C_j are exactly torsion and their generators are constructed, but native antiderivative emission is not yet wired"
	}
	return fmt.Sprintf(
		"the residue-lattice combination divisors C_j are all exactly torsion in the common field and %d Miller generator(s) g_j (div(g_j)=n_j·C_j) were constructed and divisor-verified — the integral is ELEMENTARY with primitive Σ_j (b_j/(n_j·scale_j))·log(g_j); native antiderivative emission in the result format is not yet wired",
		cert.GeneratorCount)
}
