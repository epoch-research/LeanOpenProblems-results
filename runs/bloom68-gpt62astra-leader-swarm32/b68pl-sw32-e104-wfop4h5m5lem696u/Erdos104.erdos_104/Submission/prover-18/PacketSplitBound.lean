import Submission.PacketAtlas
import Submission.PacketBridge

/-! # Newton packet estimate for a split equation in a field of meromorphic germs -/
noncomputable section
namespace Erdos104.PacketBridge
open Filter Finset Metric Set Polynomial
open ShellFaces ShellPacketLocal PacketPolynomial SlopeCertificate
open scoped Topology

/-- The meromorphic sheet bound from the split exceptional values, with no
prior choice of nearest roots, exposed faces, discriminant sectors, sheet
assignments, slope traces, or inter-site separation constants. -/
theorem splitBound (K I : Type*) [Field K] : SplitBound K I := by
  classical
  intro M mer P hu hE hsplit A w u z c h m hc hmarks hEuler hZ hm hsep
  let E := exception P
  obtain ⟨roots,hroots,hspec⟩ := split_factors_fin M E hE hsplit
  let J := Option (Fin E.natDegree)
  let C := (Finset.univ : Finset J)
  let α := fun j : J => j.elim (fun _ : ℂ => (0:ℂ)) (fun k => M.rep (roots k))
  have hα (j : J) : MeromorphicAt (α j) 0 := by cases j with
    | none => exact MeromorphicAt.const _ _
    | some j => exact mer _
  let β := fun (j : J) (t : ℂ) => c*t*deriv (α j) t
  have hβ (j : J) : MeromorphicAt (β j) 0 := by dsimp [β]; fun_prop (disch := exact hα j)
  let f := fun i => M.rep (w i)
  have hf (i : I) : MeromorphicAt (f i) 0 := mer _
  let d := fun (i : I) (j : J) => meromorphicOrderAt (f i-α j) 0
  choose ank han hmax using fun i => Finset.exists_max_image C (d i) (Finset.univ_nonempty : C.Nonempty)
  have hPne : P ≠ 0 := by rintro rfl; simp at hu
  obtain ⟨hco,hbox,hnot⟩ := coeffTable_spec M mer P hPne
  have hLC : E.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hE
  have hor : meromorphicOrderAt (M.rep E.leadingCoeff) 0 ≠ ⊤ := by
    intro h'
    obtain ⟨t,ht,ht'⟩ := ((meromorphicOrderAt_eq_top_iff.mp h').and (M.field_regular E.leadingCoeff hLC)).exists
    exact ht' ht
  let v := (meromorphicOrderAt (M.rep E.leadingCoeff) 0).untop₀
  have hv : meromorphicOrderAt (M.rep E.leadingCoeff) 0 = v := (WithTop.coe_untop₀_of_ne_top hor).symm
  have charts (j : J) : SideCharts (coeffTable M P) (A.filter (fun i => ank i=j)) f (α j) (β j)
      (fun _ => c) m c h P.natDegree := by
    intro s ξ V hV hnon hlt hsame
    obtain ⟨k,hk⟩ := hnon
    have hV' : V ⊆ A := hV.trans (filter_subset ..)
    have hnear (i : Fin E.natDegree) : meromorphicOrderAt (f k-M.rep (roots i)) 0 ≤ s := by
      have ht := hmax k (some i) (mem_univ _)
      change d k (some i) ≤ d k (ank k) at ht
      rw [(mem_filter.mp (hV hk)).2] at ht
      exact ht.trans_eq (hsame k hk).1
    obtain ⟨r,hr,N,hN⟩ := ShellPunctures.exceptional_lower ((hf k).sub (hα j))
      (fun i : Fin E.natDegree => (hf k).sub (mer (roots i))) (hsame k hk).1 hnear
      (mer E.leadingCoeff) hv hspec
    rw [(hsame k hk).2] at hN
    have htmer : MeromorphicAt (fun t : ℂ => t ^ s) 0 := by fun_prop
    have htne : ∀ᶠ t : ℂ in 𝓝[≠] 0, t^s ≠ 0 :=
      (show ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin).mono fun _ ht => zpow_ne_zero _ ht
    obtain ⟨L,hL⟩ := M.marked_affine mer hu V w u z (fun i hi => hmarks i (hV' hi)) (β j)
      (hα j) htmer htne ξ hr (n:=N) (by simpa only [zpow_natCast] using hN)
    refine PacketAtlas.fiber_of_banks (coeffTable M P) hr (K:=L) hbox ?_
      (fun i : V => hEuler i (hV' i.prop)) (fun i : V => hZ i (hV' i.prop)) ?_
    · intro i
      have H := hsame i i.prop
      change Tendsto (fun t => (f i t - α j t) / t^s) (𝓝[≠] 0) _
      simpa only [← H.2,Pi.sub_apply] using ShellPunctures.normalized_limit ((hf i).sub (hα j)) H.1
    · filter_upwards [hL] with t ⟨S,hcard,hS,htr⟩
      exact ⟨S,hcard,hS,fun i : V => htr i i.prop⟩
  have res := local_packets (coeffTable M P) A C ank (B:=P.natDegree) (fun i _ => han i) (Nat.succ_pos ..) (Nat.succ_pos ..)
    hc hco hnot (l:=fun _ : ℂ => c) tendsto_const_nhds (fun j _ => hα j) (fun j _ => hβ j)
    (fun _ _ => .of_forall fun _ => rfl) (fun i _ => hf i) hm hsep (fun j _ => by convert charts j using 1; ext; simp)
  have heq : (wdeg P+1)+(P.natDegree+1)-1 = wdeg P+P.natDegree+1 := by omega
  simpa only [heq,C,J,E,Finset.card_univ,Fintype.card_option,Fintype.card_fin] using res

end Erdos104.PacketBridge
