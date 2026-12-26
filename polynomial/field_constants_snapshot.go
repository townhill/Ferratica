package polynomial

// field_constants_snapshot.go (Ferratica-11w7i): undo for an attempt that adjoins algebraic
// constants to a field it does not own.
//
// The parallel-Risch heuristic splits irreducible quadratics over the algebraic closure and
// adjoins their roots (alpha_sqrt_m3 for t^2+t+1, parallel_risch_algebraic_closure.go) to the
// field it is given, which is the request's. When the attempt returns nothing, the string pipeline
// goes on to Integrate on that field. Over the larger constant field the algebraic-core memo
// misses (its key includes the constant field), the residue polynomial factors differently, and an
// antiderivative the exact core certified can be lost. A failed attempt must leave no trace.

// fieldConstantsSnapshot is the constant field of a differential field at one moment: the spec
// pointer, its contents, and the derivation's entries. Everything AddAlgebraicConstant changes.
type fieldConstantsSnapshot struct {
	field  *DifferentialField
	spec   *ConstantFieldSpec
	saved  ConstantFieldSpec
	derivs map[string]*RationalFunc
}

// snapshotFieldConstants records field's constant field. nil for a nil field.
func snapshotFieldConstants(field *DifferentialField) *fieldConstantsSnapshot {
	if field == nil {
		return nil
	}
	s := &fieldConstantsSnapshot{field: field, spec: field.ConstField}
	if s.spec != nil {
		s.saved = *s.spec
		s.saved.AlgebraicConstants = append([]*AlgebraicNumber(nil), s.spec.AlgebraicConstants...)
	}
	if field.DerivOp != nil {
		s.derivs = make(map[string]*RationalFunc, len(field.DerivOp.VarDeriv))
		for name, d := range field.DerivOp.VarDeriv {
			s.derivs[name] = d
		}
	}
	return s
}

// restore removes every algebraic constant adjoined since the snapshot, with its entry in the
// derivation, and puts the constant field spec back as it was. The spec is restored in place when
// there was one, because fields derived from this one share the pointer.
func (s *fieldConstantsSnapshot) restore() {
	if s == nil || s.field == nil {
		return
	}
	f := s.field
	if f.ConstField != nil && f.DerivOp != nil && f.DerivOp.VarDeriv != nil {
		was := make(map[*AlgebraicNumber]bool, len(s.saved.AlgebraicConstants))
		for _, ac := range s.saved.AlgebraicConstants {
			was[ac] = true
		}
		for _, ac := range f.ConstField.AlgebraicConstants {
			if ac == nil || was[ac] || ac.Rep == nil {
				continue
			}
			name := ac.Rep.Var
			if old, had := s.derivs[name]; had {
				f.DerivOp.VarDeriv[name] = old
			} else {
				delete(f.DerivOp.VarDeriv, name)
			}
		}
	}
	f.ConstField = s.spec
	if s.spec != nil {
		*s.spec = s.saved
	}
}
