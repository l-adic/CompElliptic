/-
Copyright (c) 2026 CompElliptic Contributors.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
Authors: Daira-Emma Hopwood
-/
import CompPoly.Fields.Pasta.Basic
import CompElliptic.Fields.Sqrt

/-!
# The Pasta (Pallas / Vesta) base and scalar prime fields

The Pallas and Vesta curves form a 2-cycle: the base field of one is the scalar field of the
other. This module names the two underlying primes `p` (Pallas base = Vesta scalar) and `q` (Pallas
scalar = Vesta base) and gives their square roots. Their Lucas/Pratt primality certificates and
`Field` instances are CompPoly's (`CompPoly.Fields.Pasta.Basic`).
-/

namespace CompElliptic.Fields.Pasta

/-- The order `p` of the Pallas base field (= the Vesta scalar field). -/
@[reducible] def PALLAS_BASE_CARD : Nat := 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001

-- It is CompPoly's prime.
example : PALLAS_BASE_CARD = _root_.Pallas.baseFieldSize := rfl

/-- The Pallas base field `F_p` (= the Vesta scalar field). -/
abbrev PallasBaseField := ZMod PALLAS_BASE_CARD

/-- `p` is prime, by CompPoly's Pratt certificate. -/
theorem PALLAS_BASE_is_prime : Nat.Prime PALLAS_BASE_CARD := _root_.Pallas.baseFieldSize_is_prime

/-- The order `q` of the Pallas scalar field (= the Vesta base field). -/
@[reducible] def PALLAS_SCALAR_CARD : Nat := 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001

-- It is CompPoly's prime.
example : PALLAS_SCALAR_CARD = _root_.Vesta.baseFieldSize := rfl

/-- The Pallas scalar field `F_q` (= the Vesta base field). -/
abbrev PallasScalarField := ZMod PALLAS_SCALAR_CARD

/-- `q` is prime, by CompPoly's Pratt certificate. -/
theorem PALLAS_SCALAR_is_prime : Nat.Prime PALLAS_SCALAR_CARD := _root_.Vesta.baseFieldSize_is_prime

/-! The instances are CompPoly's; these are their former names here. -/

@[deprecated _root_.Pallas.instFactPrimeBaseFieldSize (since := "2026-12-01")]
theorem instFactPrimePALLAS_BASE_CARD : Fact (Nat.Prime PALLAS_BASE_CARD) := inferInstance

@[deprecated _root_.Pallas.instFieldBaseField (since := "2026-12-01")]
abbrev instFieldPallasBaseField : Field PallasBaseField := inferInstance

@[deprecated _root_.Vesta.instFactPrimeBaseFieldSize (since := "2026-12-01")]
theorem instFactPrimePALLAS_SCALAR_CARD : Fact (Nat.Prime PALLAS_SCALAR_CARD) := inferInstance

@[deprecated _root_.Vesta.instFieldBaseField (since := "2026-12-01")]
abbrev instFieldPallasScalarField : Field PallasScalarField := inferInstance

/-- Vesta base field = Pallas scalar field. -/
abbrev VestaBaseField := PallasScalarField
/-- Vesta scalar field = Pallas base field. -/
abbrev VestaScalarField := PallasBaseField

/-- The Pallas base field (= the Vesta scalar field), under its `pasta_curves` letter. -/
abbrev Fp := PallasBaseField
/-- The Pallas scalar field (= the Vesta base field), under its `pasta_curves` letter. -/
abbrev Fq := PallasScalarField

/-- Tonelli–Shanks data for the Pallas base field `𝔽ₚ`: `p-1 = 2^32 · T`, with `rootOfUnity = 5ᵀ`
(`pallas.py`). -/
def pallasBase : TonelliShanks PallasBaseField where
  twoAdicity := 32
  oddPart := 0x40000000000000000000000000000000224698fc094cf91b992d30ed
  rootOfUnity := 0x2bce74deac30ebda362120830561f81aea322bf2b7bb7584bdad6fabd87ea32f

-- `√4` squares back to `4`; `√5 = none` (5 is a non-residue, cf. `Pallas.five_not_isSquare`).
example : (pallasBase.sqrt? 4).map (· ^ 2) = some 4 := by native_decide
example : pallasBase.sqrt? 5 = none := by native_decide
-- `√((-1)³ + 5) = √4`: the `y` of the test point `G = (-1, 2)`.
example : (pallasBase.sqrt? ((-1 : PallasBaseField)^3 + 5)).map (· ^ 2) = some 4 := by native_decide

/-- Tonelli–Shanks data for the Vesta base field `𝔽_q` (`= PallasScalarField`): `q-1 = 2^32 · T`,
with `rootOfUnity = 5ᵀ` (`vesta.py`). -/
def vestaBase : TonelliShanks VestaBaseField where
  twoAdicity := 32
  oddPart := 0x40000000000000000000000000000000224698fc0994a8dd8c46eb21
  rootOfUnity := 0x2de6a9b8746d3f589e5c4dfd492ae26e9bb97ea3c106f049a70e2c1102b6d05f

-- `√4` squares back to `4`; `√5 = none` (5 is a non-residue, cf. `Vesta.five_not_isSquare`).
example : (vestaBase.sqrt? 4).map (· ^ 2) = some 4 := by native_decide
example : vestaBase.sqrt? 5 = none := by native_decide
-- `√((-1)³ + 5) = √4`: the `y` of the test point `G = (-1, 2)`.
example : (vestaBase.sqrt? ((-1 : VestaBaseField)^3 + 5)).map (· ^ 2) = some 4 := by native_decide

end CompElliptic.Fields.Pasta
