package lexer

import "fmt"

// Type identifies the class of lexical item discovered by the tokenizer.
type Type int

// Supported token types.
const (
	Illegal Type = iota
	EOF

	// Literals and identifiers.
	Ident
	Number
	Imag

	// Operators and punctuation.
	Plus
	Minus
	Star
	Slash
	Caret
	LParen
	RParen
	Comma
	LBracket
	RBracket

	// Comparison signs, read in the conditions of piecewise(value, condition, ...).
	Less
	LessEqual
	Greater
	GreaterEqual
	Equal
	NotEqual

	// Bang is the sign of the factorial, after its argument. It comes after the comparison signs, which
	// IsComparison takes for a range.
	Bang

	// Signs of the language of the shell, which only a scanner of NewProgramScanner reads: := defines a name, ; ends a statement and
	// % is the last result.
	Assign
	Semicolon
	Percent
)

var typeNames = map[Type]string{
	Illegal:  "ILLEGAL",
	EOF:      "EOF",
	Ident:    "IDENT",
	Number:   "NUMBER",
	Imag:     "IMAG",
	Plus:     "PLUS",
	Minus:    "MINUS",
	Star:     "STAR",
	Slash:    "SLASH",
	Caret:    "CARET",
	LParen:   "LPAREN",
	RParen:   "RPAREN",
	Comma:    "COMMA",
	LBracket: "LBRACKET",
	RBracket: "RBRACKET",

	Less:         "<",
	LessEqual:    "<=",
	Greater:      ">",
	GreaterEqual: ">=",
	Equal:        "=",
	NotEqual:     "!=",
	Bang:         "!",

	Assign:    ":=",
	Semicolon: ";",
	Percent:   "%",
}

// String returns a stable debug name for the token type.
func (t Type) String() string {
	if name, ok := typeNames[t]; ok {
		return name
	}
	return fmt.Sprintf("Type(%d)", int(t))
}

// IsComparison reports whether the type is one of the signs < <= > >= = !=.
func (t Type) IsComparison() bool {
	return t >= Less && t <= NotEqual
}

// Position is a 1-based cursor used to track the location of tokens.
type Position struct {
	Offset int // Byte offset into source, zero-based.
	Line   int // Line number, one-based.
	Column int // Column number, one-based, counting runes.
}

// IsValid reports whether the position contains sane coordinates.
func (p Position) IsValid() bool {
	return p.Offset >= 0 && p.Line > 0 && p.Column > 0
}

// String returns a human-readable representation of the cursor.
func (p Position) String() string {
	if !p.IsValid() {
		return "<invalid>"
	}
	return fmt.Sprintf("%d:%d", p.Line, p.Column)
}

// Span marks the half-open interval [Start, End) that a token occupies.
type Span struct {
	Start Position
	End   Position
}

// IsValid reports whether the span boundaries are coherent.
func (s Span) IsValid() bool {
	if !s.Start.IsValid() || !s.End.IsValid() {
		return false
	}
	return s.Start.Offset <= s.End.Offset
}

// Width returns the number of bytes the span covers.
func (s Span) Width() int {
	if !s.IsValid() {
		return 0
	}
	return s.End.Offset - s.Start.Offset
}

// Contains reports whether pos lies within the span's half-open interval.
func (s Span) Contains(pos Position) bool {
	if !s.IsValid() || !pos.IsValid() {
		return false
	}
	return pos.Offset >= s.Start.Offset && pos.Offset < s.End.Offset
}

// Token associates a literal lexeme with its token type and source location.
type Token struct {
	Type   Type
	Lexeme string
	Span   Span
}
