package algebraic

import (
	"ferratica/polynomial"
	"errors"
	"fmt"
	"math/big"
)

// DifferentialDecomposition represents the split from Schultz §5.1 (Lemma 5.3):
// w = d(ExactPart) + SecondKindPart + ThirdKindPart.
//
// ThirdKindLogTerms stores the logarithmic terms used to build ThirdKindPart.
type DifferentialDecomposition struct {
	ExactPart         *AlgebraicFunction
	SecondKindPart    *AlgebraicFunction
	ThirdKindPart     *AlgebraicFunction
	ThirdKindLogTerms []LogTerm
}

// Reconstruct rebuilds the differential coefficient w from the decomposition:
// w = D(ExactPart) + SecondKindPart + ThirdKindPart.
func (d *DifferentialDecomposition) Reconstruct(
	D *polynomial.DiffOperator,
) (*AlgebraicFunction, error) {
	if d == nil {
		return nil, fmt.Errorf("nil decomposition")
	}
	ext := decompositionExtension(d.ExactPart, d.SecondKindPart, d.ThirdKindPart, d.ThirdKindLogTerms)
	if ext == nil {
		return nil, nil
	}

	zero := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	out := zero
	if d.ExactPart != nil {
		der, err := d.ExactPart.Deriv(D)
		if err != nil {
			return nil, err
		}
		out = out.Add(der)
	}
	if d.SecondKindPart != nil {
		out = out.Add(d.SecondKindPart)
	}
	if d.ThirdKindPart != nil {
		out = out.Add(d.ThirdKindPart)
	}
	return out, nil
}

// DecomposeDifferential computes a Schultz-style split:
// f = D(exact) + w2 + w3, where w2 is residue-free (second kind) and
// w3 is assembled from logarithmic derivatives (third kind).
func DecomposeDifferential(
	f *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*DifferentialDecomposition, error) {
	if f == nil || f.Extension == nil {
		return nil, fmt.Errorf("DecomposeDifferential: nil algebraic function/extension")
	}
	if D == nil {
		D = polynomial.CreateBaseDiffOperator(f.Extension.BaseVar)
	}
	if basis == nil {
		var err error
		basis, err = ComputeIntegralBasis(f.Extension)
		if err != nil {
			return nil, fmt.Errorf("DecomposeDifferential: integral basis required: %w", err)
		}
	}

	exact, reduced, err := HermiteReduce(f, basis, D)
	if err != nil {
		return nil, fmt.Errorf("DecomposeDifferential: HermiteReduce failed: %w", err)
	}

	var logTerms []LogTerm
	if reduced != nil && reduced.Rep != nil && !reduced.Rep.IsZero() {
		logTerms, err = IntegrateLogPart(reduced, basis, D, field, nil)
		if err != nil && !errors.Is(err, ErrNonElementaryLogPart) {
			return nil, fmt.Errorf("DecomposeDifferential: IntegrateLogPart failed: %w", err)
		}
		if errors.Is(err, ErrNonElementaryLogPart) {
			logTerms = nil
		}
	}

	return decomposeDifferentialFromReducedParts(exact, reduced, logTerms, D)
}

func decomposeDifferentialFromReducedParts(
	exactPart *AlgebraicFunction,
	reducedPart *AlgebraicFunction,
	logTerms []LogTerm,
	D *polynomial.DiffOperator,
) (*DifferentialDecomposition, error) {
	ext := decompositionExtension(exactPart, reducedPart, nil, logTerms)
	if ext == nil {
		return &DifferentialDecomposition{
			ExactPart:         exactPart,
			SecondKindPart:    reducedPart,
			ThirdKindPart:     nil,
			ThirdKindLogTerms: append([]LogTerm(nil), logTerms...),
		}, nil
	}

	zero := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	second := reducedPart
	if second == nil {
		second = zero
	}
	third := zero
	logCopy := append([]LogTerm(nil), logTerms...)

	if len(logCopy) > 0 && D != nil && reducedPart != nil && reducedPart.Rep != nil && !reducedPart.Rep.IsZero() {
		remainder, ok, err := subtractLogDerivatives(reducedPart, logCopy, D)
		if err != nil {
			return nil, err
		}
		if ok {
			if remainder == nil {
				remainder = zero
			}
			second = remainder
			minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
			third = reducedPart.Add(remainder.Scale(minusOne))
		}
	}

	return &DifferentialDecomposition{
		ExactPart:         exactPart,
		SecondKindPart:    second,
		ThirdKindPart:     third,
		ThirdKindLogTerms: logCopy,
	}, nil
}

func decompositionExtension(
	exactPart *AlgebraicFunction,
	secondKind *AlgebraicFunction,
	thirdKind *AlgebraicFunction,
	logTerms []LogTerm,
) *AlgebraicExtension {
	if exactPart != nil && exactPart.Extension != nil {
		return exactPart.Extension
	}
	if secondKind != nil && secondKind.Extension != nil {
		return secondKind.Extension
	}
	if thirdKind != nil && thirdKind.Extension != nil {
		return thirdKind.Extension
	}
	for _, term := range logTerms {
		if term.Argument != nil && term.Argument.Extension != nil {
			return term.Argument.Extension
		}
	}
	return nil
}
