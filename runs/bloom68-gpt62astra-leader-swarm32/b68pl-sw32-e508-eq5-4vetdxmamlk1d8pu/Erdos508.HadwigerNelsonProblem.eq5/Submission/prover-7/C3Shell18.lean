import Submission.C3Collar18

/-! # Active points and monochromatic subcollars on a binary shell -/

open Set Function Filter Metric Topology
open scoped Topology

namespace HN.DenseC3
noncomputable section

lemma Collar.mono {u : Circle} {s : Bool} {P Q : ℂ → Prop} (h : Collar u s P)
    (hp : ∀ y, P y → Q y) : Collar u s Q := Filter.Eventually.mono h fun y hy hs ↦ hp _ (hy hs)

lemma Collar.eventually {u : Circle} {s : Bool} {P : ℂ → Prop} (h : Collar u s P) :
    Collar u s fun y ↦ ∀ᶠ z in 𝓝 y, P z := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  intro hs
  filter_upwards [hy, (side_open s).mem_nhds hs] with z hz hzs
  exact hz hzs

lemma radial_locally_mono {c : ℂ → Fin 5} {a b : Fin 5}
    (hlocal : ∀ {p y : ℂ}, dist y p = 1 →
      (∀ᶠ q in 𝓝 p, c q ∈ ({a,b} : Set (Fin 5))) →
      (∀ᶠ q in 𝓝 y, c q ∈ ({a,b} : Set (Fin 5))) → ∃ k, ∀ᶠ q in 𝓝 p, c q = k)
    (E : Finset Circle)
    (hv : ∀ v : Circle, v ∉ E → ∃ s, Collar v s (fun z ↦ c z ∈ ({a,b} : Set (Fin 5))))
    {u : Circle} {s : Bool} (hu : Collar u s (fun z ↦ c z ∈ ({a,b} : Set (Fin 5)))) :
    ∃ i ∈ ({a,b} : Set (Fin 5)), Collar u s (fun z ↦ c z = i) := by
  classical
  let Q (v w : Circle) := if v = w then (∅ : Set ℂ) else {y | dist (v:ℂ) y = 1 ∧ dist (w:ℂ) y = 1}
  let D := ⋃ v ∈ E, ⋃ w ∈ E, Q v w
  have hD : D.Finite := by
    apply E.finite_toSet.biUnion fun v _ => ?_
    apply E.finite_toSet.biUnion fun w _ => ?_
    dsimp [Q]; split_ifs with he
    · exact finite_empty
    · exact finite_inter_spheres (fun heq ↦ he (Circle.ext heq))
  have hDn : D \ {(u:ℂ)} ∉ 𝓝 (u:ℂ) := by
    intro h; exact (mem_of_mem_nhds h).2 rfl
  have hd : (D \ {(u:ℂ)})ᶜ ∈ 𝓝 (u : ℂ) :=
    (hD.sdiff.isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl
  have active : Collar u s (fun z ↦ ∀ᶠ y in 𝓝 z, c y = c z) := by
    filter_upwards [hu.eventually, hd, isOpen_ne.mem_nhds u.coe_ne_zero,
      continuous_norm.continuousAt (gt_mem_nhds (show ‖(u:ℂ)‖ < 2 by rw [u.norm_coe]; norm_num))]
      with z hz hdz hz0 h2
    intro hs
    have hzD : z ∉ D := by
      intro h; apply hdz; refine ⟨h, ?_⟩; rintro rfl
      cases s <;> simpa [side,u.norm_coe] using hs
    have hz0' : z ≠ 0 := hz0
    have h2' : ‖z‖ < 2 := h2
    have hp := hit_prop (s := 1) (by norm_num) z hz0' 1 zero_le_one (hSq_one_pos z hz0' h2').le
    have hm := hit_prop (s := -1) (by norm_num) z hz0' 1 zero_le_one (hSq_one_pos z hz0' h2').le
    let v : Circle := ⟨hit 1 z 1,mem_sphere_zero_iff_norm.mpr hp.1⟩
    let w : Circle := ⟨hit (-1) z 1,mem_sphere_zero_iff_norm.mpr hm.1⟩
    have hgood : v ∉ E ∨ w ∉ E := by
      apply Classical.or_iff_not_imp_left.mpr
      intro h1 h2
      have h : v ∈ E ∧ w ∈ E := ⟨not_not.mp h1,h2⟩
      apply hzD
      change z ∈ (⋃ i ∈ E, ⋃ j ∈ E, Q i j)
      refine Set.mem_iUnion₂.mpr ⟨v,h.1,Set.mem_iUnion₂.mpr ⟨w,h.2,?_⟩⟩
      have hne : v ≠ w := fun hh ↦ hit_one_ne z hz0' h2' (congrArg Subtype.val hh)
      simpa [Q,hne,v,w] using And.intro hp.2 hm.2
    have hex : ∃ y : ℂ, dist y z = 1 ∧ ∀ᶠ q in 𝓝 y, c q ∈ ({a,b} : Set (Fin 5)) := by
      rcases hgood with hv' | hw'
      · obtain ⟨t,ht⟩ := hv v hv'; exact hit_Collar hz0' h2' (by norm_num : (1:ℝ)^2=1) (show hit 1 z 1 = (v:ℂ) from rfl) ht.eventually
      · obtain ⟨t,ht⟩ := hv w hw'; exact hit_Collar hz0' h2' (by norm_num : (-1:ℝ)^2=1) (show hit (-1) z 1 = (w:ℂ) from rfl) ht.eventually
    obtain ⟨y,hy,hyc⟩ := hex
    obtain ⟨k,hk⟩ := hlocal hy (hz hs) hyc
    exact hk.mono fun q hq ↦ hq.trans (mem_of_mem_nhds hk).symm
  have hboth : Collar u s (fun z ↦ c z ∈ ({a,b} : Set (Fin 5)) ∧ ∀ᶠ y in 𝓝 z, c y = c z) := by
    filter_upwards [hu,active] with z hz hz' hs
    exact ⟨hz hs, hz' hs⟩
  obtain ⟨W,hpre,⟨v,hvW⟩,hW,hcoll⟩ := connected_Collar hboth
  have hcont : ContinuousOn c W := fun y hy => by
    apply ContinuousAt.continuousWithinAt
    exact (continuousAt_const : ContinuousAt (fun _ : ℂ ↦ c y) y).congr_of_eventuallyEq (hW hy).2
  have hco := (hpre.image c hcont).subsingleton
  exact ⟨c v,(hW hvW).1, hcoll.mono fun w hw ↦ hco ⟨w,hw,rfl⟩ ⟨v,hvW,rfl⟩⟩

theorem binary_shell_impossible (c : ℂ → Fin 5) (hc : ∀ z w, dist z w = 1 → c z ≠ c w)
    {a b : Fin 5}
    (hlocal : ∀ {p y : ℂ}, dist y p = 1 →
      (∀ᶠ q in 𝓝 p, c q ∈ ({a,b} : Set (Fin 5))) →
      (∀ᶠ q in 𝓝 y, c q ∈ ({a,b} : Set (Fin 5))) → ∃ k, ∀ᶠ q in 𝓝 p, c q = k)
    (E : Finset Circle) (hE : E.card < 6)
    (hv : ∀ v : Circle, v ∉ E → ∃ s, Collar v s (fun z ↦ c z ∈ ({a,b} : Set (Fin 5)))) : False := by
  let A (i : Fin 5) := ⋃ s : Bool, {u : Circle | Collar u s (fun z => c z = i)}
  have ho (i : Fin 5) : IsOpen (A i) := isOpen_iUnion (fun s => isOpen_Collar s _)
  have hs (i : Fin 5) (u : Circle) (hu : u ∈ A i) : rot*u ∉ A i := by
    intro hv
    obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hu
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hv
    exact same_monocollar_forbidden hc hs ht
  apply no_binary_with_small_gap _ _ (ho a) (ho b) (hs _) (hs _) E _ hE
  intro u hu
  obtain ⟨s,hu'⟩ := hv u hu
  obtain ⟨i,hi,hi'⟩ := radial_locally_mono hlocal E hv hu'
  rcases hi with h | h
  · exact Or.inl (Set.mem_iUnion.mpr ⟨s,h ▸ hi'⟩)
  · exact Or.inr (Set.mem_iUnion.mpr ⟨s,(Set.mem_singleton_iff.mp h) ▸ hi'⟩)

end
end HN.DenseC3
