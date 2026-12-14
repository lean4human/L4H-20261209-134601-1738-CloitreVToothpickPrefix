-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.StatisticalMechanics.CellularAutomata.CloitreVToothpickPrefix

open D5.S3.StatisticalMechanics.CellularAutomata
open D5.S3.StatisticalMechanics.HoneycombCylinderCoordination (honeycombGraph)
open HoneycombFirstTouch (omegaDomain repositoryAdjacency repositoryNeighborLaws)

private theorem cloitre_state_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) (seed : V) (t : ℕ) :
    CloitreToothpick.state G D seed t = HoneycombFirstTouch.state G D seed t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      funext v
      simp only [CloitreToothpick.state, HoneycombFirstTouch.state, ih] <;> rfl

private theorem cloitre_cutDomain_eq (M c : ℕ) :
    CloitreToothpick.cutDomain M c = omegaDomain M c := by
  ext v
  -- Membership pairs the product bounds with the height and cut tests, in that order.
  simp only [CloitreToothpick.cutDomain, omegaDomain, HoneycombFirstTouch.domain,
    Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Ico,
    HoneycombFirstTouch.heightSum, HoneycombFirstTouch.g, HoneycombFirstTouch.part]

private theorem cloitre_birthWeight_eq (D : Finset (Bool × ℤ × ℤ)) (t : ℕ)
    (v : Bool × ℤ × ℤ) :
    @CloitreToothpick.birthWeight CloitreToothpick.graph CloitreToothpick.decAdj D t v =
      @HoneycombBirthKernel.birthWeight honeycombGraph repositoryAdjacency D t v := by
  have adjEq : (CloitreToothpick.decAdj : DecidableRel honeycombGraph.Adj) =
      repositoryAdjacency := by
    funext u w
    exact Subsingleton.elim _ _
  calc
    _ = @CloitreToothpick.birthWeight honeycombGraph repositoryAdjacency D t v :=
      congrArg (fun adj => @CloitreToothpick.birthWeight honeycombGraph adj D t v) adjEq
    _ = _ := by
      have stateEq := congrFun
        (@cloitre_state_eq (Bool × ℤ × ℤ) inferInstance honeycombGraph repositoryAdjacency
          D (false, 0, 0) t) v
      exact congrArg (fun stored : Option (ℕ × ℕ) =>
        if stored = some (t, 1) then (1 : ℤ) else 0) stateEq

private theorem cloitre_kernelEntry_eq (j c : ℕ) :
    CloitreToothpick.kernelEntry j c = HoneycombBirthKernel.birthKernelEntry j c := by
  letI : DecidableRel honeycombGraph.Adj := repositoryAdjacency
  let b := CloitreToothpick.enclosureExponent c
  let M := 2 ^ b
  let t := 2 * M - c - 1 + j
  have hc : c < 2 ^ b := by
    simpa only [b, CloitreToothpick.enclosureExponent] using
      (Nat.find_spec (show ∃ k : ℕ, c < 2 ^ k from ⟨c, Nat.lt_two_pow_self⟩))
  have first : HoneycombFirstTouch.EarliestBirthIff honeycombGraph :=
    HoneycombFirstTouch.earliestBirthIff_of_neighborLaws repositoryNeighborLaws
  have readout :
      HoneycombBirthKernel.birthKernelEntry j c =
        (HoneycombBirthKernel.delta honeycombGraph M c).coeff t :=
    HoneycombBirthKernel.kernelEntry_eq_coeff (b := b) (d := c)
      repositoryNeighborLaws first j hc
  calc
    CloitreToothpick.kernelEntry j c =
        Finset.sum (omegaDomain M c)
          (fun v => HoneycombBirthKernel.signedWeight honeycombGraph M c t v) := by
      simp only [CloitreToothpick.kernelEntry, cloitre_cutDomain_eq, cloitre_birthWeight_eq,
        HoneycombBirthKernel.signedWeight]
    _ = (HoneycombBirthKernel.delta honeycombGraph M c).coeff t :=
      (HoneycombBirthKernel.coeff_delta_on (G := honeycombGraph) (U := omegaDomain M c)
        (a := M) (d := c) (by
          intro v hv
          exact hv) t).symm
    _ = HoneycombBirthKernel.birthKernelEntry j c := readout.symm

theorem wishpool_solution : wishpool_target_prop := by
  intro j c hj hc
  simpa only [cloitre_kernelEntry_eq, CloitreToothpick.columnPeriod, CloitreToothpick.periodIndex,
    CloitreVToothpickPrefix.columnPeriod, CloitreVToothpickPrefix.periodIndex] using
    (CloitreVToothpickPrefix.result hj hc)
