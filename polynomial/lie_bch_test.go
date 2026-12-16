package polynomial

import (
	"math/big"
	"testing"
)

// Ferratica-hu6w: exact Baker-Campbell-Hausdorff expansion.
//
// Source: Hall, Chapter 5 §5.6, which records
//
//	log(e^X e^Y) = X + Y + 1/2 [X,Y] + 1/12 [X,[X,Y]] - 1/12 [Y,[X,Y]] + ...

// TestBCHMatchesHallThroughDegreeThree pins the terms the source tabulates.
func TestBCHMatchesHallThroughDegreeThree(t *testing.T) {
	terms, err := BCHExpansion(3)
	if err != nil {
		t.Fatalf("BCHExpansion: %v", err)
	}
	want := map[string]*big.Rat{
		"X":   big.NewRat(1, 1),
		"Y":   big.NewRat(1, 1),
		"XY":  big.NewRat(1, 2),  // 1/2 [X,Y]
		"XXY": big.NewRat(1, 12), // 1/12 [X,[X,Y]]
		"YXY": big.NewRat(-1, 12),
	}
	got := make(map[string]*big.Rat, len(terms))
	for _, tm := range terms {
		got[tm.Word] = tm.Coeff
	}
	if len(got) != len(want) {
		t.Fatalf("got %d terms %v, want %d", len(got), got, len(want))
	}
	for w, c := range want {
		g, ok := got[w]
		if !ok {
			t.Fatalf("missing term %s (%s); got %v", w, bchBracketString(w), got)
		}
		if g.Cmp(c) != 0 {
			t.Fatalf("coefficient of %s = %s, want %s", bchBracketString(w), g.RatString(), c.RatString())
		}
	}
}

// TestBCHDynkinProjectionRoundTrips is the real oracle, and it is independent of any published
// table: expanding the returned nested brackets back into the free ASSOCIATIVE algebra must
// reproduce log(e^X e^Y) exactly, degree by degree.
//
// This is what makes the arbitrary-degree output trustworthy. Right-nested brackets span but do
// not form a basis beyond degree two, so the printed form is not canonical and cannot be checked
// by string comparison; the associative expansion is canonical and can.
func TestBCHDynkinProjectionRoundTrips(t *testing.T) {
	for degree := 1; degree <= 7; degree++ {
		terms, err := BCHExpansion(degree)
		if err != nil {
			t.Fatalf("BCHExpansion(%d): %v", degree, err)
		}

		rebuilt := make(bchPoly)
		for _, tm := range terms {
			for w, c := range bchExpandBracketWord(tm.Word) {
				bchPolyAdd(rebuilt, w, new(big.Rat).Mul(c, tm.Coeff))
			}
		}

		want := bchLogExpXExpY(degree)
		for w, c := range want {
			g, ok := rebuilt[w]
			if !ok {
				t.Fatalf("degree %d: word %q missing from the bracket expansion (want %s)",
					degree, w, c.RatString())
			}
			if g.Cmp(c) != 0 {
				t.Fatalf("degree %d: word %q has coefficient %s, want %s",
					degree, w, g.RatString(), c.RatString())
			}
		}
		for w, g := range rebuilt {
			if _, ok := want[w]; !ok && g.Sign() != 0 {
				t.Fatalf("degree %d: bracket expansion produced a spurious word %q (%s)",
					degree, w, g.RatString())
			}
		}
	}
}

// TestBCHDegreeFourReducesByJacobi checks the degree-4 component against the published
// -1/24 [Y,[X,[X,Y]]] via the Jacobi identity rather than by string form.
//
// BCHExpansion returns -1/48[X,[Y,[X,Y]]] - 1/48[Y,[X,[X,Y]]]. Jacobi gives
// [X,[Y,[X,Y]]] = [[X,Y],[X,Y]] + [Y,[X,[X,Y]]] = [Y,[X,[X,Y]]], so the two collapse to
// -1/24[Y,[X,[X,Y]]]. Both sides are compared after expansion into the associative algebra.
func TestBCHDegreeFourReducesByJacobi(t *testing.T) {
	terms, err := BCHExpansion(4)
	if err != nil {
		t.Fatalf("BCHExpansion: %v", err)
	}
	got := make(bchPoly)
	for _, tm := range terms {
		if tm.Degree() != 4 {
			continue
		}
		for w, c := range bchExpandBracketWord(tm.Word) {
			bchPolyAdd(got, w, new(big.Rat).Mul(c, tm.Coeff))
		}
	}
	if len(got) == 0 {
		t.Fatalf("no degree-4 terms produced")
	}

	want := make(bchPoly)
	for w, c := range bchExpandBracketWord("YXXY") { // [Y,[X,[X,Y]]]
		bchPolyAdd(want, w, new(big.Rat).Mul(c, big.NewRat(-1, 24)))
	}

	for w, c := range want {
		g, ok := got[w]
		if !ok || g.Cmp(c) != 0 {
			t.Fatalf("degree-4 component differs from -1/24[Y,[X,[X,Y]]] at word %q: got %v, want %s",
				w, g, c.RatString())
		}
	}
	for w, g := range got {
		if _, ok := want[w]; !ok && g.Sign() != 0 {
			t.Fatalf("degree-4 component has an extra word %q (%s)", w, g.RatString())
		}
	}
}

// TestBCHSymmetry: swapping X and Y must negate every odd-degree bracket appropriately, since
// log(e^Y e^X) is obtained from log(e^X e^Y) by exchanging the letters. Checked in the
// associative algebra, where the statement is exact and basis-free.
func TestBCHSwapXY(t *testing.T) {
	const degree = 5
	base := bchLogExpXExpY(degree)

	terms, err := BCHExpansion(degree)
	if err != nil {
		t.Fatalf("BCHExpansion: %v", err)
	}
	swapped := make(bchPoly)
	for _, tm := range terms {
		flipped := []byte(tm.Word)
		for i := range flipped {
			if flipped[i] == 'X' {
				flipped[i] = 'Y'
			} else {
				flipped[i] = 'X'
			}
		}
		for w, c := range bchExpandBracketWord(string(flipped)) {
			bchPolyAdd(swapped, w, new(big.Rat).Mul(c, tm.Coeff))
		}
	}

	// Swapping the letters of log(e^X e^Y) gives log(e^Y e^X); recompute that directly.
	direct := make(bchPoly)
	for w, c := range base {
		flipped := []byte(w)
		for i := range flipped {
			if flipped[i] == 'X' {
				flipped[i] = 'Y'
			} else {
				flipped[i] = 'X'
			}
		}
		bchPolyAdd(direct, string(flipped), c)
	}

	for w, c := range direct {
		g, ok := swapped[w]
		if !ok || g.Cmp(c) != 0 {
			t.Fatalf("letter swap disagrees at %q: got %v, want %s", w, g, c.RatString())
		}
	}
}

func TestBCHExpansionStringAndErrors(t *testing.T) {
	s, err := BCHExpansionString("3")
	if err != nil {
		t.Fatalf("BCHExpansionString: %v", err)
	}
	for _, want := range []string{"1*X", "1*Y", "1/2*[X,Y]", "1/12*[X,[X,Y]]", "-1/12*[Y,[X,Y]]"} {
		if !containsSubstring(s, want) {
			t.Fatalf("rendered expansion %q is missing %q", s, want)
		}
	}
	if _, err := BCHExpansion(0); err == nil {
		t.Fatalf("degree 0 must be rejected")
	}
	if _, err := BCHExpansion(13); err == nil {
		t.Fatalf("degree beyond the supported bound must be rejected, not silently truncated")
	}
	if _, err := BCHExpansionString("abc"); err == nil {
		t.Fatalf("non-numeric degree must be rejected")
	}
}

func containsSubstring(haystack, needle string) bool {
	return len(haystack) >= len(needle) && (func() bool {
		for i := 0; i+len(needle) <= len(haystack); i++ {
			if haystack[i:i+len(needle)] == needle {
				return true
			}
		}
		return false
	})()
}
