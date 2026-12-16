package polynomial

import (
	"fmt"
	"math/big"
	"regexp"
	"sort"
	"strconv"
	"strings"
)

var cyclicGroupPattern = regexp.MustCompile(`(?i)^z/([0-9]+)z?$`)

func AbelianTensorString(aRaw, bRaw string) (string, error) {
	A, B, err := parseTwoAbelianGroups(aRaw, bRaw)
	if err != nil {
		return "", err
	}
	return formatAbelianOperation("tensor", abelianTensor(A, B)), nil
}

func AbelianTorString(aRaw, bRaw string) (string, error) {
	A, B, err := parseTwoAbelianGroups(aRaw, bRaw)
	if err != nil {
		return "", err
	}
	return formatAbelianOperation("Tor_1", abelianTor(A, B)), nil
}

func AbelianExtString(aRaw, bRaw string) (string, error) {
	A, B, err := parseTwoAbelianGroups(aRaw, bRaw)
	if err != nil {
		return "", err
	}
	return formatAbelianOperation("Ext^1", abelianExt(A, B)), nil
}

func AbelianHomString(aRaw, bRaw string) (string, error) {
	A, B, err := parseTwoAbelianGroups(aRaw, bRaw)
	if err != nil {
		return "", err
	}
	return formatAbelianOperation("Hom", abelianHom(A, B)), nil
}

func AbelianDerivedDataString(aRaw, bRaw string) (string, error) {
	A, B, err := parseTwoAbelianGroups(aRaw, bRaw)
	if err != nil {
		return "", err
	}
	return strings.Join([]string{
		"A = " + formatAbelianGroup(A),
		"B = " + formatAbelianGroup(B),
		"tensor = " + formatAbelianGroup(abelianTensor(A, B)),
		"Tor_1 = " + formatAbelianGroup(abelianTor(A, B)),
		"Ext^1(A,B) = " + formatAbelianGroup(abelianExt(A, B)),
		"Hom(A,B) = " + formatAbelianGroup(abelianHom(A, B)),
	}, "; "), nil
}

func parseTwoAbelianGroups(aRaw, bRaw string) (AbelianGroupDecomposition, AbelianGroupDecomposition, error) {
	A, err := ParseAbelianGroupString(aRaw)
	if err != nil {
		return AbelianGroupDecomposition{}, AbelianGroupDecomposition{}, fmt.Errorf("first group: %w", err)
	}
	B, err := ParseAbelianGroupString(bRaw)
	if err != nil {
		return AbelianGroupDecomposition{}, AbelianGroupDecomposition{}, fmt.Errorf("second group: %w", err)
	}
	return A, B, nil
}

// ParseAbelianGroupString parses sums such as Z^2 + Z/6Z + Z/10Z.
func ParseAbelianGroupString(raw string) (AbelianGroupDecomposition, error) {
	cleaned := strings.ToLower(strings.TrimSpace(raw))
	cleaned = strings.ReplaceAll(cleaned, "⊕", "+")
	cleaned = strings.ReplaceAll(cleaned, " ", "")
	if cleaned == "" || cleaned == "0" {
		return AbelianGroupDecomposition{}, nil
	}
	terms := strings.Split(cleaned, "+")
	group := AbelianGroupDecomposition{}
	for _, term := range terms {
		if term == "" {
			return AbelianGroupDecomposition{}, fmt.Errorf("empty direct-sum term in %q", raw)
		}
		switch {
		case term == "z":
			group.FreeRank++
		case strings.HasPrefix(term, "z^"):
			rank, err := strconv.Atoi(strings.TrimPrefix(term, "z^"))
			if err != nil || rank < 0 {
				return AbelianGroupDecomposition{}, fmt.Errorf("invalid free rank term %q", term)
			}
			group.FreeRank += rank
		case cyclicGroupPattern.MatchString(term):
			matches := cyclicGroupPattern.FindStringSubmatch(term)
			n, ok := new(big.Int).SetString(matches[1], 10)
			if !ok || n.Sign() <= 0 {
				return AbelianGroupDecomposition{}, fmt.Errorf("invalid cyclic order in %q", term)
			}
			if n.Cmp(big.NewInt(1)) > 0 {
				group.Torsion = append(group.Torsion, n)
			}
		default:
			return AbelianGroupDecomposition{}, fmt.Errorf("unsupported abelian group term %q", term)
		}
	}
	return canonicalizeAbelianGroup(group), nil
}

func abelianTensor(A, B AbelianGroupDecomposition) AbelianGroupDecomposition {
	out := AbelianGroupDecomposition{FreeRank: A.FreeRank * B.FreeRank}
	for i := 0; i < A.FreeRank; i++ {
		out.Torsion = appendBigIntCopies(out.Torsion, B.Torsion)
	}
	for i := 0; i < B.FreeRank; i++ {
		out.Torsion = appendBigIntCopies(out.Torsion, A.Torsion)
	}
	for _, a := range A.Torsion {
		for _, b := range B.Torsion {
			g := new(big.Int).GCD(nil, nil, a, b)
			if g.Cmp(big.NewInt(1)) > 0 {
				out.Torsion = append(out.Torsion, g)
			}
		}
	}
	return canonicalizeAbelianGroup(out)
}

func abelianTor(A, B AbelianGroupDecomposition) AbelianGroupDecomposition {
	out := AbelianGroupDecomposition{}
	for _, a := range A.Torsion {
		for _, b := range B.Torsion {
			g := new(big.Int).GCD(nil, nil, a, b)
			if g.Cmp(big.NewInt(1)) > 0 {
				out.Torsion = append(out.Torsion, g)
			}
		}
	}
	return canonicalizeAbelianGroup(out)
}

func abelianExt(A, B AbelianGroupDecomposition) AbelianGroupDecomposition {
	out := AbelianGroupDecomposition{}
	for _, a := range A.Torsion {
		for i := 0; i < B.FreeRank; i++ {
			out.Torsion = append(out.Torsion, new(big.Int).Set(a))
		}
		for _, b := range B.Torsion {
			g := new(big.Int).GCD(nil, nil, a, b)
			if g.Cmp(big.NewInt(1)) > 0 {
				out.Torsion = append(out.Torsion, g)
			}
		}
	}
	return canonicalizeAbelianGroup(out)
}

func abelianHom(A, B AbelianGroupDecomposition) AbelianGroupDecomposition {
	out := AbelianGroupDecomposition{FreeRank: A.FreeRank * B.FreeRank}
	for i := 0; i < A.FreeRank; i++ {
		out.Torsion = appendBigIntCopies(out.Torsion, B.Torsion)
	}
	for _, a := range A.Torsion {
		for _, b := range B.Torsion {
			g := new(big.Int).GCD(nil, nil, a, b)
			if g.Cmp(big.NewInt(1)) > 0 {
				out.Torsion = append(out.Torsion, g)
			}
		}
	}
	return canonicalizeAbelianGroup(out)
}

func canonicalizeAbelianGroup(group AbelianGroupDecomposition) AbelianGroupDecomposition {
	torsion := make([]*big.Int, 0, len(group.Torsion))
	for _, d := range group.Torsion {
		if d != nil && d.Cmp(big.NewInt(1)) > 0 {
			torsion = append(torsion, new(big.Int).Set(d))
		}
	}
	if len(torsion) <= 1 {
		group.Torsion = torsion
		return group
	}
	diag := zeroBigIntMatrix(len(torsion), len(torsion))
	for i, d := range torsion {
		diag[i][i] = new(big.Int).Set(d)
	}
	snf, err := IntegerSmithNormalForm(diag)
	if err != nil {
		sortBigIntFactors(torsion)
		group.Torsion = torsion
		return group
	}
	group.Torsion = snf.Cokernel.Torsion
	return group
}

func sortBigIntFactors(values []*big.Int) {
	sort.Slice(values, func(i, j int) bool {
		return values[i].Cmp(values[j]) < 0
	})
}

func appendBigIntCopies(dst, src []*big.Int) []*big.Int {
	for _, value := range src {
		dst = append(dst, new(big.Int).Set(value))
	}
	return dst
}

func formatAbelianOperation(name string, group AbelianGroupDecomposition) string {
	return fmt.Sprintf("%s = %s; free_rank = %d; torsion_invariants = %s",
		name, formatAbelianGroup(group), group.FreeRank, formatBigIntList(group.Torsion))
}
