package lexer

import (
	"strings"
	"testing"
)

// scanAll returns "TYPE:lexeme" for every token of src up to (excluding) EOF.
func scanAll(src string) []string {
	s := NewScanner(src)
	var out []string
	for {
		tok := s.Next()
		if tok.Type == EOF {
			return out
		}
		out = append(out, tok.Type.String()+":"+tok.Lexeme)
		if len(out) > 64 {
			return out
		}
	}
}

// TestScanner_ImaginarySuffixNeedsIdentifierBoundary pins that the i of "2i" is the
// imaginary unit only when it is not the first letter of a longer identifier
// (Ferratica-qxe4a). Before, "2inf" scanned as IMAG "2i" then IDENT "nf",
// i.e. 2*nf*i.
func TestScanner_ImaginarySuffixNeedsIdentifierBoundary(t *testing.T) {
	cases := []struct {
		src  string
		want []string
	}{
		// Genuine imaginary literals: the next rune is not an identifier rune.
		{"3i", []string{"IMAG:3i"}},
		{"0.1i", []string{"IMAG:0.1i"}},
		{"1.5i", []string{"IMAG:1.5i"}},
		{".5i", []string{"IMAG:.5i"}},
		{"2.25I", []string{"IMAG:2.25I"}},
		{"2i*x", []string{"IMAG:2i", "STAR:*", "IDENT:x"}},
		{"(2i)", []string{"LPAREN:(", "IMAG:2i", "RPAREN:)"}},
		{"2i+1", []string{"IMAG:2i", "PLUS:+", "NUMBER:1"}},
		{"2i-1", []string{"IMAG:2i", "MINUS:-", "NUMBER:1"}},
		{"2i^2", []string{"IMAG:2i", "CARET:^", "NUMBER:2"}},
		{"2i/3", []string{"IMAG:2i", "SLASH:/", "NUMBER:3"}},
		{"2i(x+1)", []string{"IMAG:2i", "LPAREN:(", "IDENT:x", "PLUS:+", "NUMBER:1", "RPAREN:)"}},
		{"f(2i,3)", []string{"IDENT:f", "LPAREN:(", "IMAG:2i", "COMMA:,", "NUMBER:3", "RPAREN:)"}},
		{"2i x", []string{"IMAG:2i", "IDENT:x"}},
		{"2i\n", []string{"IMAG:2i"}},
		// The i continues an identifier: it is NOT consumed, exactly as for "2x".
		{"2in", []string{"NUMBER:2", "IDENT:in"}},
		{"2inf", []string{"NUMBER:2", "IDENT:inf"}},
		{"2Inf", []string{"NUMBER:2", "IDENT:Inf"}},
		{"2ix", []string{"NUMBER:2", "IDENT:ix"}},
		{"2i2", []string{"NUMBER:2", "IDENT:i2"}},
		{"2i_", []string{"NUMBER:2", "IDENT:i_"}},
		{"2i$", []string{"NUMBER:2", "IDENT:i$"}},
		{"2iπ", []string{"NUMBER:2", "IDENT:iπ"}},
		{"0.1in", []string{"NUMBER:0.1", "IDENT:in"}},
		{".5inf", []string{"NUMBER:.5", "IDENT:inf"}},
		{"2x", []string{"NUMBER:2", "IDENT:x"}},
		// Whitespace already separated them before the fix; it must stay that way.
		{"2 in", []string{"NUMBER:2", "IDENT:in"}},
		{"2 inf", []string{"NUMBER:2", "IDENT:inf"}},
		{"2 i", []string{"NUMBER:2", "IDENT:i"}},
		{"2*i", []string{"NUMBER:2", "STAR:*", "IDENT:i"}},
		// A bare i is an identifier, and there is no scientific notation: "1e5"
		// is the number 1 followed by the identifier e5.
		{"i", []string{"IDENT:i"}},
		{"1e5", []string{"NUMBER:1", "IDENT:e5"}},
		{"1e", []string{"NUMBER:1", "IDENT:e"}},
	}
	for _, tc := range cases {
		got := scanAll(tc.src)
		if strings.Join(got, " ") != strings.Join(tc.want, " ") {
			t.Errorf("scan(%q) = %v, want %v", tc.src, got, tc.want)
		}
	}
}
