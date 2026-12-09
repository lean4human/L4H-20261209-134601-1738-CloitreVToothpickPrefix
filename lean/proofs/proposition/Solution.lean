-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.StatisticalMechanics.CellularAutomata.CloitreVToothpickPrefix

open D5.S3.StatisticalMechanics.CellularAutomata
open D5.S3.StatisticalMechanics.HoneycombCylinderCoordination (honeycombGraph)
open HoneycombFirstTouch HoneycombBirthKernel
open scoped BigOperators

private theorem cloitre_state_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) (seed : V) (t : ℕ) :
    CloitreToothpick.state G D seed t = HoneycombFirstTouch.state G D seed t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      funext v
      have atVertex := congrFun ih v
      simp only [CloitreToothpick.state, HoneycombFirstTouch.state, atVertex, ih] <;> rfl

private theorem cloitre_birthWeight_eq (G : SimpleGraph (Bool × ℤ × ℤ))
    [DecidableRel G.Adj] (D : Finset (Bool × ℤ × ℤ)) (t : ℕ)
    (v : (Bool × ℤ × ℤ)) :
    CloitreToothpick.birthWeight G D t v = HoneycombBirthKernel.birthWeight G D t v := by
  have same := congrFun (cloitre_state_eq G D (false, 0, 0) t) v
  simp only [CloitreToothpick.birthWeight, HoneycombBirthKernel.birthWeight,
    HoneycombFirstTouch.A, same]

private theorem cloitre_kernelEntry_eq (j c : ℕ) :
    CloitreToothpick.kernelEntry j c = HoneycombBirthKernel.birthKernelEntry j c := by
  letI : DecidableRel honeycombGraph.Adj := repositoryAdjacency
  let b := CloitreToothpick.enclosureExponent c
  let M := 2 ^ b
  let t := 2 * M - c - 1 + j
  let D := omegaDomain M c
  let D' := omegaDomain M (c + 1)
  have hc : c < 2 ^ b := by
    simpa only [b, CloitreToothpick.enclosureExponent] using
      (Nat.find_spec (show ∃ k : ℕ, c < 2 ^ k from ⟨c, Nat.lt_two_pow_self⟩))
  have hAdj : (CloitreToothpick.decAdj : DecidableRel honeycombGraph.Adj) =
      repositoryAdjacency := by
    funext u v
    exact Subsingleton.elim _ _
  change (∑ v ∈ D,
      @CloitreToothpick.birthWeight honeycombGraph CloitreToothpick.decAdj D t v -
        @CloitreToothpick.birthWeight honeycombGraph CloitreToothpick.decAdj D' t v) =
    kernelEntry honeycombGraph j c
  rw [hAdj, kernelEntry_eq_coeff repositoryNeighborLaws
    (earliestBirthIff_of_neighborLaws repositoryNeighborLaws) j hc]
  rw [coeff_delta_on (G := honeycombGraph) (a := M) (d := c) (U := D) (fun _ hv => hv) t] <;>
    simp only [cloitre_birthWeight_eq, signedWeight]

theorem wishpool_solution : wishpool_target_prop := by
  intro j c hj hc
  simp only [cloitre_kernelEntry_eq]
  exact CloitreVToothpickPrefix.result hj hc
