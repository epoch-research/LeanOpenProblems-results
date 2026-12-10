import Submission.Core

/-!
# Repairing a bicoloring in well-separated annuli

A coloring with at most `t` bad edges will be modified only in a ball of radius `rad t` about
its defects. Two palettes, each with two colors, suffice: we keep the old palette outside the
ball and use the other palette on the neighboring inner shell. Inside this shell the number
of defects decreases.
-/

open SimpleGraph
namespace E74
variable {V : Type*} {G : SimpleGraph V}

open scoped Classical in
/-- The closed `n`-step neighborhood of `X` inside the region `S`. -/
private noncomputable def hood (G : SimpleGraph V) (S X : Finset V) : ℕ → Finset V
  | 0 => S ∩ X
  | n+1 => hood G S X n ∪ S.filter (fun v ↦ ∃ u ∈ hood G S X n, G.Adj u v)

private theorem hood_mono (S X : Finset V) : Monotone (hood G S X) := by
  classical
  exact monotone_nat_of_le_succ (fun _ ↦ Finset.subset_union_left)

private theorem hood_sub (S X : Finset V) (n : ℕ) : hood G S X n ⊆ S := by
  classical
  induction n with
  | zero => exact Finset.inter_subset_left
  | succ n ih => exact Finset.union_subset ih (Finset.filter_subset _ _)

private theorem center_inside {S X : Finset V} (hXS : X ⊆ S) (r : ℕ) : X ⊆ hood G S X r := by
  classical
  refine Finset.Subset.trans ?_ (hood_mono S X (Nat.zero_le r))
  intro x hx
  exact Finset.mem_inter.mpr ⟨hXS hx,hx⟩

private theorem hood_step {S X : Finset V} {u v : V} {n : ℕ}
    (hu : u ∈ hood G S X n) (hv : v ∈ S) (hadj : G.Adj u v) : v ∈ hood G S X (n+1) := by
  classical
  exact Finset.mem_union_right _ <| Finset.mem_filter.mpr ⟨hv,u,hu,hadj⟩

private theorem hood_dom (S X : Finset V) (n : ℕ) : Dom G (hood G S X n) X n := by
  classical
  induction n with
  | zero =>
    intro v hv
    exact ⟨v, (Finset.mem_inter.mp hv).2, .nil, by simp, by simpa using hv⟩
  | succ n ih =>
    intro v hv
    rcases Finset.mem_union.mp hv with hv' | hv'
    · obtain ⟨x,hx,p,hp,hp'⟩ := ih v hv'
      exact ⟨x,hx,p,Nat.le_succ_of_le hp, fun z hz ↦ hood_mono S X (Nat.le_succ n) (hp' z hz)⟩
    · obtain ⟨hvS,u,hu,huv⟩ := Finset.mem_filter.mp hv'
      obtain ⟨x,hx,p,hp,hp'⟩ := ih u hu
      refine ⟨x,hx,.cons huv.symm p, ?_, ?_⟩
      · simpa using hp
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hv
        · exact hood_mono S X (Nat.le_succ n) (hp' z hz')

private theorem hood_comp {S X U Y : Finset V} {a : ℕ} (hU : U ⊆ S)
    (hY : Y ⊆ hood G S X a) (q : ℕ) : hood G U Y q ⊆ hood G S X (a+q) := by
  classical
  induction q with
  | zero => simpa only [Nat.add_zero,hood] using Finset.Subset.trans Finset.inter_subset_right hY
  | succ q ih =>
    intro v hv
    rcases Finset.mem_union.mp hv with hv' | hv'
    · exact hood_mono S X (Nat.le_succ (a+q)) (ih hv')
    · obtain ⟨hvU,u,hu,huv⟩ := Finset.mem_filter.mp hv'
      exact hood_step (ih hu) (hU hvU) huv

/-- Among `m+1` successive nested inclusions of subsets of `Y`, at least one is an equality
if `Y` has at most `m` vertices. -/
private theorem gap {m : ℕ} (L : ℕ → Finset V) (mono : Monotone L)
    (hL : ∀ n, (L n).card ≤ m) : ∃ i ≤ m, L i = L (i+1) := by
  by_contra! h
  have lower (n : ℕ) (hn : n ≤ m+1) : n ≤ (L n).card := by
    induction n with
    | zero => omega
    | succ n ih =>
      have hle := mono (n.le_succ)
      have hneq := h n (by omega)
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hle,hneq⟩)
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt hlt)
  have := lower (m+1) le_rfl
  have := hL (m+1)
  omega

private theorem endpoints {S : Finset V} {F : Finset (Sym2 V)} (h : Hit G S F) :
    ∃ (c : V → Fin 2) (Y : Finset V), Y.card ≤ 2*F.card ∧
      ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x = c y → x ∈ Y ∧ y ∈ Y := by
  classical
  obtain ⟨c,hc⟩ := h
  let Y := F.biUnion (fun e ↦ e.toFinset)
  refine ⟨c, Y, ?_, ?_⟩
  · calc Y.card
      _ ≤ F.card * 2 := Finset.card_biUnion_le_card_mul F _ 2 (by
        intro e _
        rw [Sym2.card_toFinset]
        split <;> decide)
      _ = 2*F.card := Nat.mul_comm _ _
  · intro x hx y hy hadj hcol
    have hmem : s(x,y) ∈ F := not_not.mp (fun hno ↦ hc x hx y hy hadj hno hcol)
    exact ⟨Finset.mem_biUnion.mpr ⟨_,hmem,by simp⟩, Finset.mem_biUnion.mpr ⟨_,hmem,by simp⟩⟩

/-- Starting with a coloring whose defective edges lie entirely in `X`, repair it inside
`hood G S X (rad t)`, while keeping a prescribed outer palette `p`. -/
private theorem repair (hgood : Good G) (t : ℕ) (S X : Finset V) (p : Bool) (c : V → Fin 2)
    (hXS : X ⊆ S) (hX : X.card ≤ 2*t)
    (hc : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x = c y → x ∈ X ∧ y ∈ X) :
    ∃ d : V → Bool × Fin 2,
      (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → d x ≠ d y) ∧
      ∀ v, v ∉ hood G S X (rad t) → d v = (p, c v) := by
  classical
  induction t generalizing S X p c with
  | zero =>
    have hnil : X = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨fun v ↦ (p,c v), ?_, fun _ _ ↦ rfl⟩
    intro x hx y hy hxy heq
    have hmem := (hc x hx y hy hxy (congrArg Prod.snd heq)).1
    simp [hnil] at hmem
  | succ t ih =>
    let W := hood G S X (rad (t+1))
    obtain ⟨F,hF,hhit⟩ := hgood t W X (center_inside hXS _) hX (hood_dom S X _)
    obtain ⟨c',Y,hY,hc'⟩ := endpoints hhit
    have hYt : Y.card ≤ 2*t := hY.trans (Nat.mul_le_mul_left _ hF)
    let R := rad t
    let L := fun i : ℕ ↦ Y ∩ hood G S X (i*(R+1))
    have mono : Monotone L := fun _ _ h ↦
      Finset.inter_subset_inter (Finset.Subset.refl _) (hood_mono S X (Nat.mul_le_mul_right _ h))
    obtain ⟨i,hi,hgap⟩ := gap L mono (fun _ ↦ (Finset.card_le_card Finset.inter_subset_left).trans hYt)
    let a := i*(R+1)
    let r := (i+1)*(R+1)
    have hr : r = a+R+1 := by simp only [a,r,Nat.add_mul,Nat.one_mul]; omega
    have hrR : r ≤ rad (t+1) := Nat.mul_le_mul_right _ (Nat.succ_le_succ hi)
    let U := hood G S X r
    have hUS : U ⊆ S := hood_sub S X r
    have hUW : U ⊆ W := hood_mono S X hrR
    let Z := Y ∩ U
    have hZU : Z ⊆ U := Finset.inter_subset_right
    have hZa : Z ⊆ hood G S X a := by
      change L (i+1) ⊆ _
      rw [←hgap]
      exact Finset.inter_subset_right
    obtain ⟨d,hd,hdout⟩ := ih U Z (!p) c' hZU
      ((Finset.card_le_card Finset.inter_subset_left).trans hYt) (by
        intro x hx y hy hxy hcol
        obtain ⟨hxY,hyY⟩ := hc' x (hUW hx) y (hUW hy) hxy hcol
        exact ⟨Finset.mem_inter.mpr ⟨hxY,hx⟩,Finset.mem_inter.mpr ⟨hyY,hy⟩⟩)
    let d' := fun v ↦ if v ∈ U then d v else (p,c v)
    have cross {x y : V} (hx : x ∈ U) (hy : y ∈ S) (hyU : y ∉ U) (hxy : G.Adj x y) : d' x ≠ d' y := by
      have hxout : x ∉ hood G U Z (rad t) := by
        intro hm
        have hm' := hood_step (hood_comp hUS hZa R hm) hy hxy
        apply hyU
        simpa only [U,hr] using hm'
      simp [d',hx,hyU,hdout x hxout]
    refine ⟨d', ?_, ?_⟩
    · intro x hx y hy hxy
      by_cases hxU : x ∈ U
      · by_cases hyU : y ∈ U
        · simpa [d',hxU,hyU] using hd x hxU y hyU hxy
        · exact cross hxU hy hyU hxy
      · by_cases hyU : y ∈ U
        · exact (cross hyU hx hxU hxy.symm).symm
        · have hn : c x ≠ c y := fun heq ↦ hxU (center_inside hXS _ (hc x hx y hy hxy heq).1)
          simpa [d',hxU,hyU] using hn
    · intro v hv
      have hvU : v ∉ U := fun hm ↦ hv (hUW hm)
      simp [d',hvU]

/-- Every finite region of a graph admitting the compressed local edge bounds is 4-colorable. -/
theorem fourColor (h : Good G) (S : Finset V) :
    ∃ c : V → Fin 4, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y := by
  obtain ⟨d,hd,-⟩ := repair h S.card S S false (fun _ ↦ 0) (Finset.Subset.refl _) (by omega)
    (fun _ hx _ hy _ _ ↦ ⟨hx,hy⟩)
  let e : Bool × Fin 2 ≃ Fin 4 := (finTwoEquiv.symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv
  exact ⟨e ∘ d,fun x hx y hy hxy heq ↦ hd x hx y hy hxy (e.injective heq)⟩

end E74
