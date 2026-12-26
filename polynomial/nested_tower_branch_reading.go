package polynomial

// nested_tower_branch_reading.go (Ferratica-6nbz4): the nested-tower stage acts only on an
// integrand whose radicals the field builder read exactly on principal branches.
//
// THE DEFECT. The stage certifies an antiderivative by an exact identity in the tower the builder
// made, and the service reports that certificate as "verified exactly". The identity is about the
// tower's ELEMENT. The default builder is algebraic (builder_branch_safe_radicals.go): it identifies
// radicals that agree only up to a root of unity, and the service's AST rewrites merge and split
// square roots the same way (normalizeIntegrationServiceAST). Where one of them did, the element is
// the integrand only on the region where the unwinding number of the identification vanishes
// (Corless and Jeffrey, The Unwinding Number, 1996, Theorem 5, printed pp.30-31), and the certified
// antiderivative is wrong elsewhere. Measured before this file, with a = sqrt(x + log(x)) - 1/100:
//
//	D(x*(a^2)^(1/3)) * ((a^2)^(1/3) * a^(1/3) / a)
//
// was answered x*(a^2)^(1/3), "verified exactly". The second factor is 1 only where K(2*ln a) = 0;
// on 0 < x < 0.567 it is exp(-+2*pi*i/3), and so is the error of the answer. A proof that no
// elementary integral exists has the same weakness: it is a proof about the element.
//
// THE TEST. The input AS THE EXACT CORE RECEIVED IT is built again by a second builder in branch-safe
// mode, which makes only identifications it can prove exact on principal branches and refuses the
// rest (errBranchUnsafeRadical). The reading is accepted when that build succeeds and gives the SAME
// tower, the same printed form of every generator and the same constants, all compared as written,
// and the same integrand: as written, or else as ELEMENTS of that tower, by exact arithmetic in the
// tower ring of the stage (the two can be written differently, since the service reduces sqrt(u)^2 to
// u before the core's build and the second build reduces it in the tower). Then the element the stage
// works on is the element of the exact reading, an
// identity in the tower is an identity between the principal values FOR EVERY REAL VALUE of the
// variable and of the parameters where both sides are defined, and every
// generator prints as the principal power it denotes (VarToExpr holds the power it was adjoined for).
//
// WHAT "EXACT" MEANS HERE. Branch-safe mode decides signs for real values of every symbol
// (builder_branch_safe_radicals.go: provableSign, principalPerfectRoot, mergeOfSquareRootsIsExact),
// which is this repository's semantics: variables and parameters are real, functions take principal
// values, and an answer must hold on the whole real line, cut intervals included (bead k0co7). It
// reads sqrt((x^2+100)^2) as x^2+100, exact for real x and off by a sign where Re(x^2+100) < 0, so
// an answer of the stage for T*sqrt((x^2+100)^2)/(x^2+100) is right for every real x and wrong at
// x = 0.1+11i. The existing single-radical path has the same reach (measured on origin/main with
// sqrt(x+log(x)) in place of the nested tower). This file does not claim an identity of analytic
// functions on the cut plane.
//
// It is a SUFFICIENT test. Equal strings are equal objects; a difference in naming, or in the order
// in which generators were adjoined, is read as "not the same", and the stage declines. In
// particular an input whose AST the service rewrites before the build (sqrt(sqrt(u)) -> u^(1/4),
// sqrt(A)*sqrt(B) -> sqrt(A*B)) is declined even where the rewrite is exact. Declining is not a
// verdict: the existing algebraic call follows, as it did before the stage existed.
//
// WHO HAS A RECORD. The field that integrateExprExactCore (integration_service.go) or
// integrateStringAfterCore (integrate_string.go) builds from its input, and the fields
// cloned or descended from it within the request (cloneDifferentialField, GetSubField, the field the
// hyperbolic rewrite builds, the curve field of the re-presentation). A field built any other way
// has no record, and the stage declines on it.

import (
	"fmt"
	"sort"
	"strings"
	"sync"
)

// radicalReadingCheck decides once, on first use, whether the reading of one input that the core
// integrates is the branch-safe reading of that input. reference is the signature of the core's
// reading, taken when the field was built; exact builds the input again in branch-safe mode.
type radicalReadingCheck struct {
	once      sync.Once
	reference string        // the tower of the core's reading (radicalReadingSignature)
	integrand *RationalFunc // the integrand of the core's reading
	exact     func() (*FieldBuilder, *RationalFunc, error)
	ok        bool
	why       string
}

// newRadicalReadingCheck returns the check for the reading rf that builder made, or nil when the
// tower cannot reach the nested-tower stage (no algebraic generator, or no logarithm or exponential):
// the signature is then never needed.
func newRadicalReadingCheck(builder *FieldBuilder, rf *RationalFunc, exact func() (*FieldBuilder, *RationalFunc, error)) *radicalReadingCheck {
	if builder == nil || builder.Field == nil || rf == nil || exact == nil || !fieldMayHoldNestedTower(builder.Field) {
		return nil
	}
	return &radicalReadingCheck{reference: radicalReadingSignature(builder), integrand: rf, exact: exact}
}

// holds reports whether the reading is the branch-safe one, and why not. A nil check holds nothing:
// the field has no record of how its radicals were read.
//
// sameElement decides, exactly, whether two fractions over the tower's generators are one element of
// the tower; it is asked only when the two towers are the same and the two integrands are written
// differently. A nil sameElement takes differently written integrands for different ones. The answer
// is settled by the first call.
func (c *radicalReadingCheck) holds(sameElement func(a, b *RationalFunc) bool) (bool, string) {
	if c == nil {
		return false, "nothing records how the radicals of the integrand were read (this field was not built from the input by the request's exact core)"
	}
	c.once.Do(func() {
		exact, rf, err := c.exact()
		c.exact = nil
		switch {
		case err != nil:
			c.why = fmt.Sprintf("the input does not build with identifications of radicals that are exact on principal branches (%v)", err)
		case exact == nil || exact.Field == nil || rf == nil:
			c.why = "the input gave no branch-safe reading to compare with"
		case radicalReadingSignature(exact) != c.reference:
			c.why = "a branch-safe build of the input gives a different tower, so the reading the core works on was rewritten before the build or identifies radicals that agree only up to a root of unity"
		case rationalFuncSignature(rf) != rationalFuncSignature(c.integrand) && (sameElement == nil || !sameElement(rf, c.integrand)):
			c.why = "a branch-safe build of the input gives the same tower and an integrand that was not shown to be the same element of it"
		default:
			c.ok = true
		}
		c.integrand = nil
	})
	return c.ok, c.why
}

func rationalFuncSignature(rf *RationalFunc) string {
	var b strings.Builder
	sigWriteRationalFunc(&b, rf)
	return b.String()
}

// sameTowerElement reports whether a and b, fractions over the tower's generators, are one element of
// the tower: both denominators are units of the tower ring (proved by an inverse) and
// a.Num*b.Den - b.Num*a.Den has the normal form 0. false is "not shown", never "different".
func (rep *nestedTowerRepresentation) sameTowerElement(a, b *RationalFunc) bool {
	if rep == nil || rep.tower == nil || a == nil || b == nil {
		return false
	}
	for _, den := range []*PolyMV{a.Den, b.Den} {
		if den == nil || den.IsZero() {
			return false
		}
		if rep.tower.freeOfGens(den) {
			continue
		}
		if _, unit := rep.tower.inverse(rep.tower.fromPolyMV(den)); !unit {
			return false
		}
	}
	return towerElemIsZero(rep.tower.fromPolyMV(a.Num.Mul(b.Den).Sub(b.Num.Mul(a.Den))))
}

// fieldMayHoldNestedTower is a necessary condition for the nested-tower stage: an algebraic generator
// and a logarithm or an exponential (nested_tower_block.go takes its monomial from those two kinds).
func fieldMayHoldNestedTower(field *DifferentialField) bool {
	algebraic, monomial := false, false
	for _, ext := range field.Extensions {
		if ext == nil {
			continue
		}
		switch ext.Type {
		case ExtensionAlgebraic:
			algebraic = true
		case ExtensionLog, ExtensionExp:
			monomial = true
		}
	}
	return algebraic && monomial
}

// radicalReadingSignature renders one reading: the tower with its derivation, what is known of the
// builder's constants, how each generator and constant prints, and the integrand. Two readings with
// equal signatures are the same reading.
func radicalReadingSignature(fb *FieldBuilder) string {
	var b strings.Builder
	sigWriteDifferentialField(&b, fb.Field)
	sigWriteDiffOperator(&b, fb.Field.DerivOp)
	sigWriteBuilderConstants(&b, fb.Field)
	names := make([]string, 0, len(fb.VarToExpr))
	for name := range fb.VarToExpr {
		names = append(names, name)
	}
	sort.Strings(names)
	b.WriteString(";shown=[")
	for _, name := range names {
		info := fb.VarToExpr[name]
		fmt.Fprintf(&b, "%q=%q(%q)/%q;", name, info.FuncName, info.ArgStr, info.Display)
	}
	b.WriteString("]")
	return b.String()
}

// sigWriteBuilderConstants renders what the parameter registry records about the builder's own
// constants among the field's constant symbols: the name, the class of the values of a dependent-log
// constant and the argument of a Log(r). sigWriteDifferentialField renders the DECLARED parameters
// only, and a proof that treats constant symbols as indeterminates is passed on or withheld by these
// records (genericProofCoversBuilderConstants), so two fields that differ only here must not share a
// memo entry of the nested-tower stage.
func sigWriteBuilderConstants(b *strings.Builder, f *DifferentialField) {
	b.WriteString(";bconsts=[")
	if f != nil && f.DerivOp != nil {
		names := make([]string, 0, len(f.DerivOp.ConstantVars))
		for name, constant := range f.DerivOp.ConstantVars {
			if constant && !f.FreeParameters.IsDeclared(name) {
				names = append(names, name)
			}
		}
		sort.Strings(names)
		for _, name := range names {
			class, dependent := f.FreeParameters.dependentLogConstantClassOf(name)
			fmt.Fprintf(b, "%q:%d/%t", name, int(class), dependent)
			if arg, ok := f.FreeParameters.logOfRationalArg(name); ok {
				b.WriteString("=log(" + arg.RatString() + ")")
			}
			b.WriteByte(';')
		}
	}
	b.WriteByte(']')
}
