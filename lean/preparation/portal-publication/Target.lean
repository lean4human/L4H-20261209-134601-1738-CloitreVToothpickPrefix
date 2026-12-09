import Mathlib

def CloitreToothpick.edge (x y a b : ℤ) : Prop :=
  (x = a ∧ y = b) ∨ (x = a + 1 ∧ y = b) ∨ (x = a ∧ y = b + 1)

/-- The honeycomb graph of §2.1, with `false` denoting A and `true` denoting B. -/
def CloitreToothpick.graph : SimpleGraph (Bool × ℤ × ℤ) where
  Adj u v :=
    (u.1 = false ∧ v.1 = true ∧ CloitreToothpick.edge u.2.1 u.2.2 v.2.1 v.2.2) ∨
    (v.1 = false ∧ u.1 = true ∧ CloitreToothpick.edge v.2.1 v.2.2 u.2.1 u.2.2)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by rintro ⟨b, x, y⟩ h; cases b <;> simp_all⟩

def CloitreToothpick.decAdj : DecidableRel CloitreToothpick.graph.Adj := by
  intro u v
  unfold CloitreToothpick.graph CloitreToothpick.edge
  infer_instance

def CloitreToothpick.sendingNeighbors {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (t : ℕ)
    (prior : V → Option (ℕ × ℕ)) (v : V) : Finset V :=
  D.filter fun w => G.Adj v w ∧ prior w = some (t, 1)

/-- Definition 3. A vertex stores its first proposal time and positive multiplicity. -/
def CloitreToothpick.state {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (seed : V) :
    ℕ → V → Option (ℕ × ℕ)
  | 0, v => if v ∈ D ∧ v = seed then some (0, 1) else none
  | t + 1, v =>
      match CloitreToothpick.state G D seed t v with
      | some data => some data
      | none =>
          if v ∈ D then
            let count :=
              (CloitreToothpick.sendingNeighbors G D t (CloitreToothpick.state G D seed t) v).card
            if count = 0 then none else some (t + 1, count)
          else none

/-- The truncated triangle Ω_{M,c} of §4.1. -/
def CloitreToothpick.cutDomain (M c : ℕ) : Finset (Bool × ℤ × ℤ) :=
  (Finset.product (Finset.univ : Finset Bool)
    (Finset.product (Finset.Ico (0 : ℤ) M) (Finset.Ico (0 : ℤ) M))).filter fun v =>
      v.2.1 + v.2.2 < (M : ℤ) ∧
        2 * v.2.1 + v.2.2 + (if v.1 then 1 else 0) < ((2 * M - c : ℕ) : ℤ)

/-- The birth indicator at time `t` for the seed A(0, 0), valued in ℤ. -/
def CloitreToothpick.birthWeight (G : SimpleGraph (Bool × ℤ × ℤ))
    [DecidableRel G.Adj] (D : Finset (Bool × ℤ × ℤ)) (t : ℕ)
    (v : (Bool × ℤ × ℤ)) : ℤ :=
  if CloitreToothpick.state G D (false, 0, 0) t v = some (t, 1) then 1 else 0

def CloitreToothpick.enclosureExponent (c : ℕ) : ℕ :=
  Nat.find (show ∃ b : ℕ, c < 2 ^ b from ⟨c, Nat.lt_two_pow_self⟩)

/-- Equation (17), read at the least dyadic height strictly greater than `c`. -/
def CloitreToothpick.kernelEntry (j c : ℕ) : ℤ :=
  let M := 2 ^ CloitreToothpick.enclosureExponent c
  let t := 2 * M - c - 1 + j
  let D := CloitreToothpick.cutDomain M c
  let D' := CloitreToothpick.cutDomain M (c + 1)
  Finset.sum D fun v =>
    @CloitreToothpick.birthWeight CloitreToothpick.graph CloitreToothpick.decAdj D t v -
      @CloitreToothpick.birthWeight CloitreToothpick.graph CloitreToothpick.decAdj D' t v

def CloitreToothpick.columnPeriod (j : ℕ) : ℕ := 2 ^ (j.log2 + 2)

/-- The representative in (43), using the integer remainder on the signed offset. -/
def CloitreToothpick.periodIndex (j p r : ℕ) : ℕ :=
  ((j : ℤ) - 1 + (((r : ℤ) - j + 1) % p)).toNat

/-- Cloitre, §9, prefix-correction question for the kernel columns of (43). -/
def wishpool_target_prop : Prop :=
  ∀ j c : ℕ, 1 ≤ j → c + 2 ≤ j →
    let p := CloitreToothpick.columnPeriod j
    let index := CloitreToothpick.periodIndex j p (c % p)
    CloitreToothpick.kernelEntry j c = CloitreToothpick.kernelEntry j (c + p) ∧
      CloitreToothpick.kernelEntry j (c + p) = CloitreToothpick.kernelEntry j index ∧
      CloitreToothpick.kernelEntry j c - CloitreToothpick.kernelEntry j index = 0
