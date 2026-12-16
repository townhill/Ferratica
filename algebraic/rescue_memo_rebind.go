// algebraic/rescue_memo_rebind.go
//
// Keys and re-binding for the process-global log-part rescue memos (Ferratica-of4t):
// soleOrbitRescueCache, multiOrbitRebuildCache (k_divisor_sum.go) and mixedOrbitRescueCache
// (log_part.go).
//
// THE TWO HAZARDS
//
//  1. Extension identity. The memoized values are LogTerms holding *AlgebraicFunction values bound
//     to ONE *AlgebraicExtension, and AlgebraicFunction.Add / Mul compare extensions BY POINTER and
//     panic ("cannot add elements from different extensions"). The pipeline re-enters
//     IntegrateLogPart with a freshly built extension object that prints identically (the
//     point-at-infinity shift rebuilds the moved model on every outer pass), so a key made of
//     strings alone returned terms bound to the OLD object. That panicked in the y7kl gate on
//     (1-x^3)^(1/3)/(1-x) (polynomial TestReflectedCubicRadicalPairsBothIntegrate) for the mixed
//     rescue memo, which is therefore keyed on the pointer. The two memos below exist precisely
//     BECAUSE re-entries build fresh objects (the sole-orbit memo took
//     TestDim2TorsionEmission_IntegrateWithField from ~10 minutes to ~1 s), so keying them on the
//     pointer would silently defeat them; they are keyed on the PRESENTATION and re-bind on a hit.
//
//  2. Constant field. The memos are process-global and their string keys did not mention the
//     constant field. One printed name (say a) is a free parameter in one integration and an
//     algebraic constant with a minimal polynomial in another; those relations live in
//     *polynomial.DifferentialField (ConstField, Extensions) and *polynomial.DiffOperator
//     (ConstantVars, VarDeriv), never in the strings, so terms found over Q(a)(x) would be reused
//     over Q(sqrt 2)(x).
//
// Why re-binding is exact. An *AlgebraicExtension is nothing but (MinimalPoly, BaseVar, ExtVar);
// it carries no other state. Two such objects with equal (MinimalPoly, BaseVar, ExtVar) over the SAME constant field K present
// the same ring K(x)[y]/(F), and re-binding an AlgebraicFunction's Rep to the other object is the
// identity map between them. The derivation on that ring is forced: a derivation of K(x) extends
// UNIQUELY to a separable algebraic extension, with
//
//	D y = -kappa_D(F)(y) / (dF/dy)(y)
//
// (Bronstein, Symbolic Integration I, Theorem 3.2.3, "3 Differential Fields.pdf" PDF page 9 = printed
// p.83). So a re-bound term has the SAME derivative as the original, and the exact derivative
// verification that accepted the original remains valid for the copy. If the constant fields differ
// the two presentations are DIFFERENT rings even when they print the same, and that is a cache miss.
package algebraic

import (
	"fmt"
	"sort"
	"strings"
	"sync/atomic"

	"ferratica/polynomial"
)

// rescueMemoStats counts memo traffic. They are diagnostics for the tests (a hit must be provable
// without timing), not a control path.
var rescueMemoStats struct {
	soleHits, soleRebinds, soleRebindDeclines    atomic.Int64
	multiHits, multiRebinds, multiRebindDeclines atomic.Int64
}

// rescuePresentationSignature is the canonical string of the presentation a rescue memo entry is
// valid for:
//
//	ring{base=<BaseVar>;ext=<ExtVar>;F=<MinimalPoly>}|cf{<field>;D=<derivation>[;fieldD=<derivation>]}
//
// where <field> is "trivial" or
//
//	base=<field base>;canon=<bool>;const=[<var>=<rep>:<minpoly>@<root index>;...];cvar=<ConstVar>;
//	tower=[<var>:<type>:<minpoly>:<operand>:<deriv>;...]
//
// and a derivation renders as d[<var>'=<D var>;...(sorted)]k[<constant var>;...(sorted)]. The ring
// part is what sameAlgebraicExtensionModel compares. The cf part lists EVERY relation that changes
// the meaning of a name: the algebraic constants with their minimal polynomials and chosen roots,
// every tower generator with its type and defining data (an algebraic generator with a rational
// minimal polynomial is a constant too, see constantFieldIsNumberField), the derivation of every
// variable, and the symbolic parameters (ConstantVars), which are the names that have NO relation.
//
// The signature is canonical in what it OMITS as well: a nil field and a field with no algebraic
// constants and no tower generators are the same presentation (constant field Q(params), the
// derivation being rendered separately) and both render as "trivial". The pipeline hands the same
// integrand to IntegrateLogPart once with a nil field and once with the empty field it builds
// itself, and a signature that told them apart would turn the second call into a miss, which is the
// cost these memos exist to avoid. For the same reason the field's own copy of the derivation is
// rendered only when its CONTENT differs from D's, never by pointer identity, and the
// CanonicalConstantArithmetic flag is rendered as UseCanonicalConstantArithmetic does (it is a no-op
// without algebraic constants).
func rescuePresentationSignature(ext *AlgebraicExtension, D *polynomial.DiffOperator, field *polynomial.DifferentialField) string {
	var b strings.Builder
	if ext == nil || ext.MinimalPoly == nil {
		b.WriteString("ring{nil}")
	} else {
		fmt.Fprintf(&b, "ring{base=%s;ext=%s;F=%s}", ext.BaseVar, ext.ExtVar, ext.MinimalPoly.String())
	}
	b.WriteString("|")
	b.WriteString(rescueConstantFieldSignature(D, field))
	return b.String()
}

// rescueConstantFieldSignature renders the constant-field half of rescuePresentationSignature.
func rescueConstantFieldSignature(D *polynomial.DiffOperator, field *polynomial.DifferentialField) string {
	var b strings.Builder
	b.WriteString("cf{")
	var algConsts []*polynomial.AlgebraicNumber
	var tower []*polynomial.Extension
	if field != nil {
		if field.ConstField != nil {
			for _, ac := range field.ConstField.AlgebraicConstants {
				if ac != nil {
					algConsts = append(algConsts, ac)
				}
			}
		}
		for _, e := range field.Extensions {
			if e != nil {
				tower = append(tower, e)
			}
		}
	}
	if len(algConsts) == 0 && len(tower) == 0 {
		b.WriteString("trivial")
	} else {
		fmt.Fprintf(&b, "base=%s;canon=%t;const=[", field.BaseVar, field.UseCanonicalConstantArithmetic())
		for _, ac := range algConsts {
			repVar := ""
			if ac.Rep != nil {
				repVar = ac.Rep.Var
			}
			fmt.Fprintf(&b, "%s=%s:%s@%d;", repVar, sigPolyMV(ac.Rep), sigPolyMV(ac.MinimalPoly), ac.RootIndex)
		}
		cvar := ""
		if field.ConstField != nil {
			cvar = field.ConstField.ConstVar
		}
		fmt.Fprintf(&b, "];cvar=%s;tower=[", cvar)
		for _, e := range tower {
			fmt.Fprintf(&b, "%s:%d:%s:%s:%s;", e.Var, int(e.Type), sigPolyOverField(e.MinimalPoly), sigRationalFunc(e.Operand), sigRationalFunc(e.Deriv))
		}
		b.WriteString("]")
	}
	// The operator the log part actually differentiates with is D; the field carries its own copy
	// (usually equal in content). The copy is rendered only when it says something different.
	ds := sigDiffOperator(D)
	fmt.Fprintf(&b, ";D=%s", ds)
	if field != nil {
		if fs := sigDiffOperator(field.DerivOp); fs != ds {
			fmt.Fprintf(&b, ";fieldD=%s", fs)
		}
	}
	b.WriteString("}")
	return b.String()
}

func sigPolyMV(p *polynomial.PolyMV) string {
	if p == nil {
		return "nil"
	}
	return p.String()
}

func sigPolyOverField(p *polynomial.PolyOverField) string {
	if p == nil {
		return "nil"
	}
	return p.String()
}

func sigRationalFunc(r *polynomial.RationalFunc) string {
	if r == nil {
		return "nil"
	}
	return r.String()
}

func sigDiffOperator(D *polynomial.DiffOperator) string {
	if D == nil {
		return "nil"
	}
	names := make([]string, 0, len(D.VarDeriv))
	for v := range D.VarDeriv {
		names = append(names, v)
	}
	sort.Strings(names)
	var b strings.Builder
	b.WriteString("d[")
	for _, v := range names {
		fmt.Fprintf(&b, "%s'=%s;", v, sigRationalFunc(D.VarDeriv[v]))
	}
	b.WriteString("]k[")
	params := make([]string, 0, len(D.ConstantVars))
	for v, isConst := range D.ConstantVars {
		if isConst {
			params = append(params, v)
		}
	}
	sort.Strings(params)
	for _, v := range params {
		b.WriteString(v)
		b.WriteString(";")
	}
	b.WriteString("]")
	return b.String()
}

// soleOrbitRescueKey is the key of soleOrbitRescueCache: the presentation signature, the reduced
// remainder f and the residue factor. The terms are bound to basis.Extension (every construction
// that produces them builds its AlgebraicFunctions on it).
func soleOrbitRescueKey(f *AlgebraicFunction, factor *polynomial.PolyOverField, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField) string {
	return rescuePresentationSignature(basis.Extension, D, field) + "|" + f.Rep.String() + "|" + factor.String()
}

// multiOrbitRebuildKey is the key of multiOrbitRebuildCache: the presentation signature and the
// reduced remainder f.
func multiOrbitRebuildKey(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField) string {
	return rescuePresentationSignature(basis.Extension, D, field) + "|" + f.Rep.String()
}

// mixedOrbitRescueKey is the key of mixedOrbitRescueCache. That memo stays keyed on the extension
// POINTER (its values include errors and certificates whose content is bound to the object and
// cannot be re-bound), so the pointer is in the key next to the full presentation signature, which
// adds the constant field the strings omit. The signature also makes a recycled address of a dead
// extension harmless: it can only meet an entry of an equal presentation.
func mixedOrbitRescueKey(f *AlgebraicFunction, Rz *polynomial.PolyOverField, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField) string {
	return fmt.Sprintf("%p|%s|%s|%s", basis.Extension, rescuePresentationSignature(basis.Extension, D, field), f.Rep.String(), Rz.String())
}

// maxRebindDepth bounds the VerifyAs recursion of rebindLogTerm. Real terms nest at most one level
// (a reduced generator and its Miller product); the bound only turns a malformed self-referential
// slice into a decline instead of a stack overflow.
const maxRebindDepth = 16

// rebindLogTerm returns a deep copy of term with every extension-bound value re-bound to ext, and
// ok=false when it cannot do that EXACTLY. It never returns a term that still references another
// extension.
//
// The extension-bound fields of LogTerm are exactly two (TestRebindLogTerm_EveryExtensionBoundFieldIsHandled
// enumerates the struct by reflection so that a new field forces a decision here):
//
//   - Argument, an *AlgebraicFunction, re-bound to ext with its Rep copied;
//   - VerifyAs, a []LogTerm, re-bound recursively.
//
// Coeff (RationalFunc), CoeffPoly, AlgArgument and RootCoeffPoly (PolyOverField) are plain data of
// package polynomial, which cannot name an AlgebraicExtension; they are copied structurally
// (coefficients are immutable and shared). ResidueScale, IsArcsin, IsArctan, ExplicitQuadratic,
// ExplicitRootPair and ExplicitRootPairConstantNorm are scalars, carried by the struct copy.
//
// A term is NOT rebound (ok=false) when an Argument has no Rep or no extension, or is bound to an
// extension that is not the SAME MODEL as ext (equal MinimalPoly, BaseVar and ExtVar): re-binding
// across different models is not the identity, so it would be wrong, not merely unproved. The
// caller treats that as a cache miss. Exactness of the same-model re-binding: see the file comment
// (Bronstein, Symbolic Integration I, Theorem 3.2.3, p.83).
func rebindLogTerm(term LogTerm, ext *AlgebraicExtension) (LogTerm, bool) {
	return rebindLogTermDepth(term, ext, 0)
}

func rebindLogTermDepth(term LogTerm, ext *AlgebraicExtension, depth int) (LogTerm, bool) {
	if ext == nil || ext.MinimalPoly == nil || depth > maxRebindDepth {
		return LogTerm{}, false
	}
	out := term // scalars; every pointer-valued field is replaced below
	if term.Argument != nil {
		a, ok := rebindAlgebraicFunction(term.Argument, ext)
		if !ok {
			return LogTerm{}, false
		}
		out.Argument = a
	}
	out.CoeffPoly = clonePolyOverFieldChain(term.CoeffPoly)
	out.AlgArgument = clonePolyOverFieldChain(term.AlgArgument)
	out.RootCoeffPoly = clonePolyOverFieldChain(term.RootCoeffPoly)
	if term.VerifyAs != nil {
		out.VerifyAs = make([]LogTerm, len(term.VerifyAs))
		for i, v := range term.VerifyAs {
			rv, ok := rebindLogTermDepth(v, ext, depth+1)
			if !ok {
				return LogTerm{}, false
			}
			out.VerifyAs[i] = rv
		}
	}
	return out, true
}

// rebindLogTerms rebinds a slice, all or nothing.
func rebindLogTerms(terms []LogTerm, ext *AlgebraicExtension) ([]LogTerm, bool) {
	if terms == nil {
		return nil, true
	}
	out := make([]LogTerm, len(terms))
	for i, t := range terms {
		rt, ok := rebindLogTerm(t, ext)
		if !ok {
			return nil, false
		}
		out[i] = rt
	}
	return out, true
}

// rebindAlgebraicFunction copies af onto ext, provided af is bound to the same model.
func rebindAlgebraicFunction(af *AlgebraicFunction, ext *AlgebraicExtension) (*AlgebraicFunction, bool) {
	if af == nil || af.Rep == nil || af.Extension == nil || ext == nil {
		return nil, false
	}
	if !sameAlgebraicExtensionModel(af.Extension, ext) {
		return nil, false
	}
	return &AlgebraicFunction{Rep: clonePolyOverFieldChain(af.Rep), Extension: ext}, true
}

// clonePolyOverFieldChain copies the term list of p. The coefficients are RationalFuncs, which are
// immutable and shared.
func clonePolyOverFieldChain(p *polynomial.PolyOverField) *polynomial.PolyOverField {
	if p == nil {
		return nil
	}
	out := &polynomial.PolyOverField{Var: p.Var, Const: p.Const}
	tail := &out.Head
	for t := p.Head; t != nil; t = t.Next {
		nt := &polynomial.TermOverField{Coeff: t.Coeff, Exp: t.Exp}
		*tail = nt
		tail = &nt.Next
	}
	return out
}
