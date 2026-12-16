package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// Baker-Campbell-Hausdorff expansion, exact over Q to any requested bracket degree.
//
// Source: Hall, "Lie Groups, Lie Algebras, and Representations", Chapter 5 (§5.6, "The Series
// Form of the BCH Formula"), CAS New Math Sources/Lie theory/.  The text records the expansion
// through degree three,
//
//	log(e^X e^Y) = X + Y + 1/2 [X,Y] + 1/12 [X,[X,Y]] - 1/12 [Y,[X,Y]] + ...
//
// and this file computes it to arbitrary degree rather than tabulating those coefficients.
//
// METHOD.  Work in the free associative Q-algebra on the noncommuting letters X and Y, truncated
// above the requested degree, and form
//
//	Z = log(e^X e^Y)
//
// directly from the exponential and logarithm series.  Z is a Lie element (this is the content of
// the BCH theorem), and Dynkin's projection recovers its bracket form: a homogeneous degree-n
// word a_1 a_2 ... a_n maps to the right-nested bracket [a_1,[a_2,[...,[a_{n-1},a_n]...]]] and the
// degree-n component satisfies
//
//	Z_n = (1/n) * pi(Z_n).
//
// So each word of length n contributes its coefficient divided by n to the corresponding nested
// bracket.  No coefficient is hard-coded and nothing is approximated.

// bchWord is a word in the free algebra: a string over the letters 'X' and 'Y'. The empty string
// is the identity.
type bchWord = string

// bchPoly is a truncated element of the free associative algebra, mapping words to coefficients.
type bchPoly map[bchWord]*big.Rat

func bchPolyAdd(dst bchPoly, w bchWord, c *big.Rat) {
	if c == nil || c.Sign() == 0 {
		return
	}
	if cur, ok := dst[w]; ok {
		cur.Add(cur, c)
		if cur.Sign() == 0 {
			delete(dst, w)
		}
		return
	}
	dst[w] = new(big.Rat).Set(c)
}

// bchMul multiplies two truncated polynomials, discarding words longer than maxDeg.
func bchMul(a, b bchPoly, maxDeg int) bchPoly {
	out := make(bchPoly)
	for wa, ca := range a {
		for wb, cb := range b {
			if len(wa)+len(wb) > maxDeg {
				continue
			}
			bchPolyAdd(out, wa+wb, new(big.Rat).Mul(ca, cb))
		}
	}
	return out
}

// bchExpOfLetter returns the truncated exponential series of a single letter.
func bchExpOfLetter(letter byte, maxDeg int) bchPoly {
	out := make(bchPoly)
	fact := big.NewInt(1)
	for i := 0; i <= maxDeg; i++ {
		if i > 0 {
			fact.Mul(fact, big.NewInt(int64(i)))
		}
		out[strings.Repeat(string(letter), i)] = new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Set(fact))
	}
	return out
}

// bchLogOfOnePlus computes log(1+p) = sum_{m>=1} (-1)^(m+1) p^m / m, truncated at maxDeg. The
// argument must have no constant term, which makes the sum finite after truncation.
func bchLogOfOnePlus(p bchPoly, maxDeg int) bchPoly {
	out := make(bchPoly)
	power := bchPoly{"": big.NewRat(1, 1)}
	for m := 1; m <= maxDeg; m++ {
		power = bchMul(power, p, maxDeg)
		if len(power) == 0 {
			break
		}
		sign := big.NewRat(1, int64(m))
		if m%2 == 0 {
			sign.Neg(sign)
		}
		for w, c := range power {
			if w == "" {
				continue
			}
			bchPolyAdd(out, w, new(big.Rat).Mul(c, sign))
		}
	}
	return out
}

// bchLogExpXExpY returns the truncated associative expansion of log(e^X e^Y).
func bchLogExpXExpY(maxDeg int) bchPoly {
	prod := bchMul(bchExpOfLetter('X', maxDeg), bchExpOfLetter('Y', maxDeg), maxDeg)
	delete(prod, "") // subtract the identity: log(1+p) needs p with no constant term
	return bchLogOfOnePlus(prod, maxDeg)
}

// BCHTerm is one right-nested bracket of the Dynkin form, with its rational coefficient. Word is
// the letter sequence a_1...a_n standing for [a_1,[a_2,[...,[a_{n-1},a_n]...]]]; a length-1 word
// is the bare generator.
type BCHTerm struct {
	Coeff *big.Rat
	Word  string
}

// Degree is the bracket degree (number of letters) of the term.
func (t BCHTerm) Degree() int { return len(t.Word) }

// String renders the nested bracket, e.g. "1/12*[X,[X,Y]]".
func (t BCHTerm) String() string {
	return fmt.Sprintf("%s*%s", t.Coeff.RatString(), bchBracketString(t.Word))
}

func bchBracketString(word string) string {
	if len(word) == 0 {
		return "0"
	}
	if len(word) == 1 {
		return string(word[0])
	}
	return fmt.Sprintf("[%s,%s]", string(word[0]), bchBracketString(word[1:]))
}

// BCHExpansion returns the Dynkin form of log(e^X e^Y) up to and including bracket degree
// maxDegree, as right-nested bracket terms sorted by degree and then lexicographically.
//
// PRESENTATION CAVEAT. Right-nested brackets SPAN each homogeneous component but are not a basis
// of the free Lie algebra beyond degree two -- they still satisfy the Jacobi identity -- so the
// output is a correct Lie expression but not a canonical normal form. Two runs agree, and low
// degrees reproduce the textbook terms exactly, but a degree-4 answer may look different from a
// published one that has been rewritten with Jacobi. For example this returns
// -1/48[X,[Y,[X,Y]]] - 1/48[Y,[X,[X,Y]]], which Jacobi turns into the usual
// -1/24[Y,[X,[X,Y]]]. Correctness is therefore checked by EXPANDING back into the free
// associative algebra (see bchExpandBracketWord), never by string comparison against a table.
//
// Words whose innermost pair repeats a letter are dropped: [a,a] = 0 makes the whole nested
// bracket vanish, so keeping them would only clutter the output with zero terms.
func BCHExpansion(maxDegree int) ([]BCHTerm, error) {
	if maxDegree < 1 {
		return nil, fmt.Errorf("BCHExpansion: degree must be at least 1, got %d", maxDegree)
	}
	if maxDegree > 12 {
		// The free algebra has 2^d words of degree d; the truncated product is exponential in
		// the degree. Twelve keeps the exact computation bounded while going far past the
		// degree-three expansion the source tabulates.
		return nil, fmt.Errorf("BCHExpansion: degree %d exceeds the supported bound of 12", maxDegree)
	}

	assoc := bchLogExpXExpY(maxDegree)

	collected := make(map[string]*big.Rat)
	for word, coeff := range assoc {
		n := len(word)
		if n == 0 {
			continue
		}
		if n >= 2 && word[n-2] == word[n-1] {
			continue // innermost [a,a] = 0
		}
		scaled := new(big.Rat).Quo(coeff, new(big.Rat).SetInt64(int64(n)))
		// Normalise the innermost bracket by antisymmetry, [b,a] = -[a,b], so that the two
		// orientations of a nested word collect instead of being reported separately. This is
		// what turns the raw projection 1/4[X,Y] - 1/4[Y,X] into the familiar 1/2[X,Y], and
		// 1/36[X,[X,Y]] - 1/18[X,[Y,X]] into 1/12[X,[X,Y]].
		if n >= 2 && word[n-2] > word[n-1] {
			word = word[:n-2] + string(word[n-1]) + string(word[n-2])
			scaled.Neg(scaled)
		}
		if cur, ok := collected[word]; ok {
			cur.Add(cur, scaled)
		} else {
			collected[word] = scaled
		}
	}

	out := make([]BCHTerm, 0, len(collected))
	for word, coeff := range collected {
		if coeff.Sign() == 0 {
			continue
		}
		out = append(out, BCHTerm{Coeff: coeff, Word: word})
	}
	sort.Slice(out, func(i, j int) bool {
		if len(out[i].Word) != len(out[j].Word) {
			return len(out[i].Word) < len(out[j].Word)
		}
		return out[i].Word < out[j].Word
	})
	return out, nil
}

// bchExpandBracketWord expands a right-nested bracket word back into the free associative algebra,
// which is what makes the Dynkin projection checkable rather than merely asserted.
func bchExpandBracketWord(word string) bchPoly {
	if len(word) == 0 {
		return bchPoly{}
	}
	if len(word) == 1 {
		return bchPoly{word: big.NewRat(1, 1)}
	}
	inner := bchExpandBracketWord(word[1:])
	left := bchPoly{string(word[0]): big.NewRat(1, 1)}
	out := make(bchPoly)
	for w, c := range bchMul(left, inner, len(word)) {
		bchPolyAdd(out, w, c)
	}
	for w, c := range bchMul(inner, left, len(word)) {
		bchPolyAdd(out, w, new(big.Rat).Neg(c))
	}
	return out
}

// BCHExpansionString is the command-layer entry point: the BCH series to the requested bracket
// degree, one term per line.
func BCHExpansionString(degreeRaw string) (string, error) {
	degree, err := lieParsePositiveInt(degreeRaw)
	if err != nil {
		return "", fmt.Errorf("bch_expansion: %w", err)
	}
	terms, err := BCHExpansion(degree)
	if err != nil {
		return "", err
	}
	if len(terms) == 0 {
		return "0", nil
	}
	parts := make([]string, 0, len(terms))
	for _, t := range terms {
		parts = append(parts, t.String())
	}
	return strings.Join(parts, " + "), nil
}

func lieParsePositiveInt(raw string) (int, error) {
	s := strings.TrimSpace(raw)
	if s == "" {
		return 0, fmt.Errorf("expected a positive integer, got an empty argument")
	}
	n := 0
	for _, ch := range s {
		if ch < '0' || ch > '9' {
			return 0, fmt.Errorf("expected a positive integer, got %q", raw)
		}
		n = n*10 + int(ch-'0')
		if n > 1000 {
			return 0, fmt.Errorf("value %q is too large", raw)
		}
	}
	if n == 0 {
		return 0, fmt.Errorf("expected a positive integer, got %q", raw)
	}
	return n, nil
}
