import Submission.RollSig23
import Submission.FrameStack29

/-! # Entropy of the actual ordered nonloop, nonbad edge matrix
Only the coarse residue, the coarse upper quotient, and the local packet profile on each
common factor must be stored. No information distinguishing the two representations in the
middle is lost: both the filtered transition weights and the collision flags are retained.
-/
namespace Erdos66.Roll
open Finset
open scoped Classical
variable (M : Model)

theorem Model.shared_eq_inter23 {s t : ℕ} (hst : t ≤ s) (hl : M.left t≤M.left s) :
    M.shared23 t s = M.wall t ∩ M.wall s := by
  ext c
  simp only [shared23, wall, mem_Ico,mem_inter]
  omega

/-- The same sparse record works also for a slice with its stages ordered backwards.
The two cases correspond to distinct asymmetric tests on the very same root data. -/
theorem Model.goodGraphs_eq23 {n n' t s q : ℕ} (hst : t ≤ s) (hl : M.left t≤M.left s)
    (hmid : M.left s≤t) (hq : 0<q) (kA : M.k t∣q) (kB : M.k s∣q) (qR : q∣M.L s)
    (hlo : n%M.L s=n'%M.L s) (hhi : n/M.U t=n'/M.U t) (hp : M.packetEq23 n n' t s q) :
    M.goodGraph23 n t s = M.goodGraph23 n' t s ∧ M.goodGraph23 n s t = M.goodGraph23 n' s t := by
  have hsum (r : ℕ) (hr : r<q) (i j : Key) (d : ℕ) (hd : d<2) (e : ℕ) (he : e<2) :
      let ia:=r%M.k t; let ib:=complement q (n%q) r%M.k s
      M.innerStat23 n t s ia ib i j d e = M.innerStat23 n' t s ia ib i j d e := by
    dsimp only
    apply M.middleCount29_congr hmid (M.ktag23 t i) (M.ktag23 s j) _ hd he
    intro c hc u hu v hv
    exact (hp ⟨r,hr⟩ c hc).1 _ _ u hu v hv
  have D := M.shared_eq_inter23 hst hl
  constructor
  · simp only [M.goodGraph23_forward]
    apply M.edges_eq_of_profile23 hst hl hmid hq kA kB qR _ _ hlo hhi _ hsum
    intro r hr
    apply not_congr
    simp only [Model.badIJ23, ←D]
    exact exists_congr fun c ↦ and_congr_right fun hc ↦ exists_congr fun d ↦ exists_congr fun e ↦
      ((hp ⟨r,hr⟩ c hc).2 d e).1
  · funext i j
    rw [M.goodGraph23_swap, M.goodGraph23_swap]
    apply congrFun₂ (M.edges_eq_of_profile23 hst hl hmid hq kA kB qR _ _ hlo hhi _ hsum)
    intro r hr
    apply not_congr
    simp only [Model.badIJ23, inter_comm (M.wall s), ←D]
    exact exists_congr fun c ↦ and_congr_right fun hc ↦ exists_congr fun d ↦ exists_congr fun e ↦
      ((hp ⟨r,hr⟩ c hc).2 d e).2

private theorem card_stat_of_dependsOn23 {T P A : Type*} [DecidableEq P] [DecidableEq A] (s : Finset T) (sig : T → P) (f : T → A)
    (hf : ∀ x ∈ s, ∀ y ∈ s, sig x = sig y → f x = f y) :
    (s.image f).card ≤ (s.image sig).card := by
  classical
  have h : ∀ a : s.image sig, ∃ x ∈ s, sig x = a.val := fun a ↦ mem_image.mp a.property
  choose rep hrep href using h
  calc
    _ ≤ (univ.image (fun a : s.image sig => f (rep a))).card := card_le_card (by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      let u : s.image sig := ⟨sig x, mem_image_of_mem _ hx⟩
      exact mem_image.mpr ⟨u, mem_univ _,hf _ (hrep _) x hx (href _)⟩)
    _ ≤ Fintype.card ↥(s.image sig) := card_image_le
    _ = _ := Fintype.card_coe _

/-- Cardinal bound valid for *any* finite target set and any finite sparse packet code.
The outputs concern the full ordered matrices. There is no need to record a bipartite
graph orientation or a target-dependent cutoff in the code alphabet. -/
theorem Model.goodGraph23_cards {t s q B : ℕ} (hst : t ≤ s) (hl : M.left t≤M.left s)
    (hmid : M.left s≤t) (hq : 0<q) (kA : M.k t∣q) (kB : M.k s∣q) (qR : q∣M.L s)
    (targets : Finset ℕ) (hB : ∀ n∈targets,n≤B) {T : Type*} [Fintype T] (code : ℕ → T)
    (hc : ∀ n∈targets, ∀ n'∈targets, n%q=n'%q → code n=code n' → M.packetEq23 n n' t s q) :
    (targets.image fun n ↦ M.goodGraph23 n t s).card ≤ M.L s * (B / M.U t + 1) * Fintype.card T ∧
    (targets.image fun n ↦ M.goodGraph23 n s t).card ≤ M.L s * (B / M.U t + 1) * Fintype.card T := by
  classical
  let coarse (n : ℕ) := (n%M.L s,n/M.U t)
  let sig (n : ℕ) := (coarse n, code n)
  have H : (targets.image sig).card ≤ M.L s * (B/M.U t+1) * Fintype.card T := by
    calc
      _ ≤ (((range (M.L s)) ×ˢ range (B/M.U t+1)) ×ˢ (univ : Finset T)).card := card_le_card (by
        intro z hz
        obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
        exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (M.L_pos _)),
          mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hB n hn)))⟩, mem_univ _⟩)
      _ = _ := by simp
  have hw : ∀ n∈targets, ∀ n'∈targets, sig n=sig n' →
      M.goodGraph23 n t s = M.goodGraph23 n' t s ∧ M.goodGraph23 n s t = M.goodGraph23 n' s t := by
    intro n hn n' hn' h
    obtain ⟨⟨hlo,hhi⟩,hcode⟩ : (n%M.L s = n'%M.L s ∧ n/M.U t=n'/M.U t) ∧ code n=code n' := by
      simpa only [sig,coarse,Prod.mk.injEq] using h
    have hqq : n%q=n'%q := by rw [←Nat.mod_mod_of_dvd n qR, hlo,Nat.mod_mod_of_dvd n' qR]
    exact M.goodGraphs_eq23 hst hl hmid hq kA kB qR hlo hhi (hc n hn n' hn' hqq hcode)
  constructor
  · exact (card_stat_of_dependsOn23 targets sig _ (fun x h y h' he ↦ (hw x h y h' he).1)).trans H
  · exact (card_stat_of_dependsOn23 targets sig _ (fun x h y h' he ↦ (hw x h y h' he).2)).trans H

end Erdos66.Roll
