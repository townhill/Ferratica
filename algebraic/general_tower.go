package algebraic

import (
	"ferratica/polynomial"
	"fmt"
)

// ExtensionType categorizes the type of algebraic extension at a tower level.
type ExtensionType int

const (
	// ExtQuadratic represents √Δ (degree 2)
	ExtQuadratic ExtensionType = iota
	// ExtCubic represents ∛Δ (degree 3)
	ExtCubic
	// ExtGeneral represents a root of a general irreducible polynomial
	ExtGeneral
)

func (et ExtensionType) String() string {
	switch et {
	case ExtQuadratic:
		return "Quadratic"
	case ExtCubic:
		return "Cubic"
	case ExtGeneral:
		return "General"
	default:
		return "Unknown"
	}
}

// Degree returns the degree of this extension type.
func (et ExtensionType) Degree() int {
	switch et {
	case ExtQuadratic:
		return 2
	case ExtCubic:
		return 3
	case ExtGeneral:
		return -1 // Must be determined from MinimalPoly
	default:
		return 1
	}
}

// TowerLevel represents one extension level in a Liouvillian tower.
// For radicals (quadratic/cubic), the minimal polynomial is y^n - Δ.
// For general extensions, the minimal polynomial can be any irreducible polynomial.
type TowerLevel struct {
	Type        ExtensionType             // Type of extension
	MinimalPoly *polynomial.PolyOverField // The defining polynomial (y^n - Δ for radicals)
	ExtVar      string                    // Variable name for this level's generator
	Delta       *polynomial.RationalFunc  // The radicand for radical extensions (nil for general)
	Degree      int                       // Degree of this extension
}

// NewQuadraticLevel creates a tower level for √Δ.
func NewQuadraticLevel(delta *polynomial.RationalFunc, extVar string) *TowerLevel {
	// Minimal polynomial: y² - Δ
	one := polynomial.NewRationalOne()
	negDelta := delta.Neg()
	minPoly := polynomial.NewPolyOverFieldMonomial(extVar, one, 2).Add(
		polynomial.NewPolyOverFieldConst(negDelta),
	)
	return &TowerLevel{
		Type:        ExtQuadratic,
		MinimalPoly: minPoly,
		ExtVar:      extVar,
		Delta:       delta,
		Degree:      2,
	}
}

// NewCubicLevel creates a tower level for ∛Δ.
func NewCubicLevel(delta *polynomial.RationalFunc, extVar string) *TowerLevel {
	// Minimal polynomial: y³ - Δ
	one := polynomial.NewRationalOne()
	negDelta := delta.Neg()
	minPoly := polynomial.NewPolyOverFieldMonomial(extVar, one, 3).Add(
		polynomial.NewPolyOverFieldConst(negDelta),
	)
	return &TowerLevel{
		Type:        ExtCubic,
		MinimalPoly: minPoly,
		ExtVar:      extVar,
		Delta:       delta,
		Degree:      3,
	}
}

// NewGeneralLevel creates a tower level for a root of a general irreducible polynomial.
func NewGeneralLevel(minPoly *polynomial.PolyOverField, extVar string) *TowerLevel {
	return &TowerLevel{
		Type:        ExtGeneral,
		MinimalPoly: minPoly,
		ExtVar:      extVar,
		Delta:       nil,
		Degree:      minPoly.Degree(),
	}
}

// GeneralTower supports Liouvillian extensions with mixed extension types.
// It can hold quadratic, cubic, and general algebraic extensions.
//
// The tower structure is:
//
//	K ⊂ K(α₁) ⊂ K(α₁,α₂) ⊂ ...
//
// where each αᵢ is a root of the minimal polynomial at Levels[i].
// Elements are represented as polynomials in the generators with coefficients
// in the base field K = Q(BaseVar).
type GeneralTower struct {
	BaseVar string                   // The base variable (e.g., "x")
	D       *polynomial.DiffOperator // The derivation operator
	Levels  []*TowerLevel            // The extension levels from bottom to top
}

// NewGeneralTower creates a new empty tower over the base field.
func NewGeneralTower(baseVar string, D *polynomial.DiffOperator) (*GeneralTower, error) {
	if baseVar == "" {
		return nil, fmt.Errorf("GeneralTower: baseVar is required")
	}
	if D == nil {
		D = &polynomial.DiffOperator{
			VarDeriv: make(map[string]*polynomial.RationalFunc),
		}
		D.VarDeriv[baseVar] = polynomial.NewRationalOne()
	}
	return &GeneralTower{
		BaseVar: baseVar,
		D:       D,
		Levels:  nil,
	}, nil
}

// Dim returns the dimension of the tower as a vector space over the base field.
// This is the product of the degrees of all levels.
func (t *GeneralTower) Dim() int {
	if t == nil || len(t.Levels) == 0 {
		return 1
	}
	dim := 1
	for _, level := range t.Levels {
		dim *= level.Degree
	}
	return dim
}

// Depth returns the number of extension levels.
func (t *GeneralTower) Depth() int {
	if t == nil {
		return 0
	}
	return len(t.Levels)
}

// IsEmpty returns true if the tower has no extensions (just the base field).
func (t *GeneralTower) IsEmpty() bool {
	return t == nil || len(t.Levels) == 0
}

// AdjoinQuadratic adjoins √Δ to the tower.
func (t *GeneralTower) AdjoinQuadratic(delta *polynomial.RationalFunc) (*GeneralTower, error) {
	if delta == nil || delta.IsZero() {
		return nil, fmt.Errorf("GeneralTower.AdjoinQuadratic: delta cannot be zero")
	}

	// Check if already representable (TODO: square class check)

	extVar := fmt.Sprintf("α%d", len(t.Levels)+1)
	level := NewQuadraticLevel(delta, extVar)

	newLevels := make([]*TowerLevel, len(t.Levels)+1)
	copy(newLevels, t.Levels)
	newLevels[len(t.Levels)] = level

	return &GeneralTower{
		BaseVar: t.BaseVar,
		D:       t.D,
		Levels:  newLevels,
	}, nil
}

// AdjoinCubic adjoins ∛Δ to the tower.
func (t *GeneralTower) AdjoinCubic(delta *polynomial.RationalFunc) (*GeneralTower, error) {
	if delta == nil || delta.IsZero() {
		return nil, fmt.Errorf("GeneralTower.AdjoinCubic: delta cannot be zero")
	}

	extVar := fmt.Sprintf("α%d", len(t.Levels)+1)
	level := NewCubicLevel(delta, extVar)

	newLevels := make([]*TowerLevel, len(t.Levels)+1)
	copy(newLevels, t.Levels)
	newLevels[len(t.Levels)] = level

	return &GeneralTower{
		BaseVar: t.BaseVar,
		D:       t.D,
		Levels:  newLevels,
	}, nil
}

// AdjoinGeneral adjoins a root of a general irreducible polynomial.
func (t *GeneralTower) AdjoinGeneral(minPoly *polynomial.PolyOverField, extVar string) (*GeneralTower, error) {
	if minPoly == nil || minPoly.Degree() < 1 {
		return nil, fmt.Errorf("GeneralTower.AdjoinGeneral: invalid minimal polynomial")
	}
	if extVar == "" {
		extVar = fmt.Sprintf("α%d", len(t.Levels)+1)
	}

	level := NewGeneralLevel(minPoly, extVar)

	newLevels := make([]*TowerLevel, len(t.Levels)+1)
	copy(newLevels, t.Levels)
	newLevels[len(t.Levels)] = level

	return &GeneralTower{
		BaseVar: t.BaseVar,
		D:       t.D,
		Levels:  newLevels,
	}, nil
}

// MultiIndex represents a multi-index for tower basis elements.
// For a tower with levels of degrees [d₁, d₂, ..., dₖ],
// a multi-index (e₁, e₂, ..., eₖ) with 0 ≤ eᵢ < dᵢ
// corresponds to the basis element α₁^e₁ · α₂^e₂ · ... · αₖ^eₖ.
type MultiIndex []int

// ToLinear converts a multi-index to a linear index for storage.
func (idx MultiIndex) ToLinear(degrees []int) int {
	if len(idx) != len(degrees) {
		return -1
	}
	linear := 0
	mult := 1
	for i := len(idx) - 1; i >= 0; i-- {
		linear += idx[i] * mult
		mult *= degrees[i]
	}
	return linear
}

// FromLinear converts a linear index back to a multi-index.
func FromLinear(linear int, degrees []int) MultiIndex {
	if len(degrees) == 0 {
		return nil
	}
	idx := make(MultiIndex, len(degrees))
	for i := len(degrees) - 1; i >= 0; i-- {
		idx[i] = linear % degrees[i]
		linear /= degrees[i]
	}
	return idx
}

// GeneralTowerElem is an element of a GeneralTower.
// It is represented as a linear combination of basis monomials
// α₁^e₁ · α₂^e₂ · ... · αₖ^eₖ with coefficients in K = Q(BaseVar).
type GeneralTowerElem struct {
	Tower  *GeneralTower
	coeffs []*polynomial.RationalFunc // Indexed by linear multi-index
}

// NewGeneralTowerElemZero creates the zero element.
func NewGeneralTowerElemZero(t *GeneralTower) *GeneralTowerElem {
	dim := t.Dim()
	coeffs := make([]*polynomial.RationalFunc, dim)
	for i := range coeffs {
		coeffs[i] = polynomial.NewRationalZero()
	}
	return &GeneralTowerElem{Tower: t, coeffs: coeffs}
}

// NewGeneralTowerElemFromRF creates a tower element from a base field element.
func NewGeneralTowerElemFromRF(t *GeneralTower, r *polynomial.RationalFunc) *GeneralTowerElem {
	elem := NewGeneralTowerElemZero(t)
	if r == nil {
		r = polynomial.NewRationalZero()
	}
	elem.coeffs[0] = r // Multi-index (0,0,...,0) = base element
	return elem
}

// NewGeneralTowerElemOne creates the identity element (1).
func NewGeneralTowerElemOne(t *GeneralTower) *GeneralTowerElem {
	return NewGeneralTowerElemFromRF(t, polynomial.NewRationalOne())
}

// GetCoeff returns the coefficient for a given multi-index.
func (e *GeneralTowerElem) GetCoeff(idx MultiIndex) *polynomial.RationalFunc {
	degrees := e.degrees()
	linear := idx.ToLinear(degrees)
	if linear < 0 || linear >= len(e.coeffs) {
		return polynomial.NewRationalZero()
	}
	return e.coeffs[linear]
}

// SetCoeff sets the coefficient for a given multi-index.
func (e *GeneralTowerElem) SetCoeff(idx MultiIndex, c *polynomial.RationalFunc) {
	degrees := e.degrees()
	linear := idx.ToLinear(degrees)
	if linear < 0 || linear >= len(e.coeffs) {
		return
	}
	if c == nil {
		c = polynomial.NewRationalZero()
	}
	e.coeffs[linear] = c
}

// degrees returns the degree list for multi-index conversion.
func (e *GeneralTowerElem) degrees() []int {
	if e.Tower == nil || len(e.Tower.Levels) == 0 {
		return nil
	}
	degs := make([]int, len(e.Tower.Levels))
	for i, level := range e.Tower.Levels {
		degs[i] = level.Degree
	}
	return degs
}

// IsZero returns true if all coefficients are zero.
func (e *GeneralTowerElem) IsZero() bool {
	if e == nil {
		return true
	}
	for _, c := range e.coeffs {
		if c != nil && !c.IsZero() {
			return false
		}
	}
	return true
}

// IsBaseOnly returns true if only the base coefficient (multi-index 0) is non-zero.
func (e *GeneralTowerElem) IsBaseOnly() bool {
	if e == nil {
		return true
	}
	for i := 1; i < len(e.coeffs); i++ {
		if e.coeffs[i] != nil && !e.coeffs[i].IsZero() {
			return false
		}
	}
	return true
}

// Copy creates a deep copy of the element.
func (e *GeneralTowerElem) Copy() *GeneralTowerElem {
	if e == nil {
		return nil
	}
	coeffs := make([]*polynomial.RationalFunc, len(e.coeffs))
	for i, c := range e.coeffs {
		if c != nil {
			// Create a copy by simplifying
			coeffs[i] = c.Simplify()
		} else {
			coeffs[i] = polynomial.NewRationalZero()
		}
	}
	return &GeneralTowerElem{Tower: e.Tower, coeffs: coeffs}
}

// String returns a string representation of the element.
func (e *GeneralTowerElem) String() string {
	if e == nil || e.IsZero() {
		return "0"
	}
	result := ""
	degrees := e.degrees()
	for i, c := range e.coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		if result != "" {
			result += " + "
		}
		idx := FromLinear(i, degrees)
		basisStr := ""
		for j, exp := range idx {
			if exp > 0 {
				if basisStr != "" {
					basisStr += "*"
				}
				if exp == 1 {
					basisStr += e.Tower.Levels[j].ExtVar
				} else {
					basisStr += fmt.Sprintf("%s^%d", e.Tower.Levels[j].ExtVar, exp)
				}
			}
		}
		if basisStr == "" {
			result += c.String()
		} else {
			result += fmt.Sprintf("(%s)*%s", c.String(), basisStr)
		}
	}
	if result == "" {
		return "0"
	}
	return result
}

// GeneralExtensionRequiredError signals that a tower extension is needed to proceed.
type GeneralExtensionRequiredError struct {
	Type        ExtensionType
	Delta       *polynomial.RationalFunc  // For radical extensions
	MinimalPoly *polynomial.PolyOverField // For general extensions
	Row         int                       // Row in the system where this arose
	Col         int                       // Column/pivot position
	Reason      string
}

func (e *GeneralExtensionRequiredError) Error() string {
	if e == nil {
		return "general extension required"
	}
	return fmt.Sprintf("general extension (%s) required at (%d,%d): %s",
		e.Type.String(), e.Row, e.Col, e.Reason)
}

// Scale multiplies all coefficients by a scalar from the base field.
func (e *GeneralTowerElem) Scale(c *polynomial.RationalFunc) *GeneralTowerElem {
	if e == nil || c == nil || c.IsZero() {
		return NewGeneralTowerElemZero(e.Tower)
	}
	result := e.Copy()
	for i := range result.coeffs {
		if result.coeffs[i] != nil {
			result.coeffs[i] = result.coeffs[i].Mul(c)
		}
	}
	return result
}
