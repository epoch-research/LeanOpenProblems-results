import Submission.Local4Base

/-! # Random relabelling of the panel

We never enumerate the relabelling group. Equality of footprints constructs an actual
permutation by matching the fibers of `(pocket, membership)`, after a permutation of
blocks. Uniform averaging is invariant by right multiplication in the finite group.
-/
namespace Erdos1020.Local4
open Finset
abbrev Bin := (B × Bool) ⊕ Unit
abbrev gap : Bin := .inr ()
abbrev cen (i : B) : Bin := .inl (i,true)
abbrev tail (i : B) : Bin := .inl (i,false)
def bin (v : V) : Bin := if h : v.val < 16 then
  Sum.inl (⟨v.val/4, by omega⟩, decide (v.val % 4 = 0)) else gap

def pocket (p : Bin) : Edge := univ.filter (fun v ↦ bin v = p)
def occ (e : Edge) (p : Bin) : ℕ := (e.filter (fun v ↦ bin v = p)).card
abbrev Entry := ℕ × ℕ
abbrev Key := Multiset Entry × ℕ
def entry (e : Edge) (i : B) : Entry := (occ e (cen i), occ e (tail i))
def key (e : Edge) : Key := (univ.val.map (entry e),occ e gap)

private theorem align {α β : Type*} [Fintype α] [DecidableEq β] (f g : α → β)
    (h : ∀ b, (univ.filter (fun x ↦ f x = b)).card = (univ.filter (fun x ↦ g x = b)).card) :
    ∃ p : Equiv.Perm α, ∀ x, g (p x) = f x := by
  let t (b : β) : {x // f x = b} ≃ {x // g x = b} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype, Fintype.card_subtype]; exact h b)
  exact ⟨Equiv.ofFiberEquiv t, Equiv.ofFiberEquiv_map t⟩

def rebin (σ : Equiv.Perm B) : Equiv.Perm Bin :=
  (σ.prodCongr (Equiv.refl Bool)).sumCongr (Equiv.refl Unit)

/-- Block permutation and vertex permutation, keeping the distinguished slot in each block. -/
def symmetries : Subgroup (Equiv.Perm V × Equiv.Perm B) where
  carrier := {g | ∀ v, bin (g.1 v) = rebin g.2 (bin v)}
  one_mem' v := by change bin v = rebin 1 (bin v); cases bin v <;> rfl
  mul_mem' {g h} hg hh v := by
    change bin (g.1 (h.1 v)) = _
    rw [hg,hh]; cases q : bin v <;> rfl
  inv_mem' {g} hg v := by
    have h := hg (g.1.symm v)
    rw [Equiv.apply_symm_apply] at h
    change bin (g.1.symm v) = _
    rw [h]; cases q : bin (g.1.symm v) with
    | inl p => rcases p with ⟨i,c⟩; change Sum.inl (i,c) = Sum.inl (g.2.symm (g.2 i),c); simp
    | inr u => rfl

abbrev G := ↥symmetries
noncomputable instance : Fintype G := Fintype.ofFinite G
abbrev vert (g : G) := g.val.1
abbrev blocks (g : G) := g.val.2
abbrev move (g : G) (e : Edge) := e.map (vert g).toEmbedding
theorem bin_move (g : G) (v : V) : bin (vert g v) = rebin (blocks g) (bin v) := g.property v

private theorem pocket_card (p : Bin) : (pocket p).card =
    match p with | .inl (_,true) => 1 | _ => 3 := by revert p; decide
private theorem pocket_card_rebin (σ : Equiv.Perm B) (p : Bin) :
    (pocket (rebin σ p)).card = (pocket p).card := by
  rw [pocket_card,pocket_card]; rcases p with ⟨i,c⟩|u
  · cases c <;> rfl
  · rfl
private theorem fiber_card (e : Edge) (p : Bin) (b : Bool) :
    (univ.filter (fun v ↦ (bin v, decide (v ∈ e)) = (p,b))).card =
    if b then occ e p else (pocket p).card - occ e p := by
  have hh : (pocket p).filter (· ∈ e) = e.filter (bin · = p) := by ext; simp [pocket,and_comm]
  cases b with
  | true => congr 1; ext; simp [and_comm]
  | false =>
    have he : (univ.filter (fun v ↦ (bin v, decide (v ∈ e)) = (p,false))) =
        (pocket p).filter (· ∉ e) := by ext; simp [pocket]
    rw [he]; have hc := card_filter_add_card_filter_not (s:=pocket p) (· ∈ e)
    rw [hh] at hc; change _ = _ - (e.filter _).card; omega

/-- Two sets with the same footprint really are coupled by a legal label bijection. -/
theorem transport {a b : Edge} (h : key a = key b) : ∃ g : G, move g a = b := by
  obtain ⟨σ,hσ⟩ := align (entry a) (entry b) (fun k ↦ by
    have hk := congrArg (Multiset.count k) (congrArg Prod.fst h)
    simpa only [key,Multiset.count_map,← filter_val,card_def,eq_comm (a:=k)] using hk)
  have oc (p : Bin) : occ a p = occ b (rebin σ p) := by
    rcases p with ⟨i,c⟩|⟨⟩
    · cases c
      · exact (congrArg Prod.snd (hσ i)).symm
      · exact (congrArg Prod.fst (hσ i)).symm
    · exact congrArg Prod.snd h
  obtain ⟨π,hπ⟩ := align (fun v ↦ (rebin σ (bin v), decide (v ∈ a)))
    (fun v ↦ (bin v, decide (v ∈ b))) (by
      rintro ⟨p,c⟩; obtain ⟨p,rfl⟩ := (rebin σ).surjective p
      have eq : ∀ v, (rebin σ (bin v), decide (v ∈ a)) = (rebin σ p,c) ↔
          (bin v, decide (v ∈ a)) = (p,c) := fun v ↦ by simp
      simp_rw [eq]
      rw [fiber_card,fiber_card,oc,pocket_card_rebin])
  refine ⟨⟨(π,σ),fun v ↦ congrArg Prod.fst (hπ v)⟩,?_⟩
  ext w; obtain ⟨v,rfl⟩ := π.surjective w
  change π v ∈ a.map π.toEmbedding ↔ π v ∈ b
  change π.toEmbedding v ∈ a.map _ ↔ _
  rw [mem_map']; simpa using (congrArg Prod.snd (hπ v)).symm

/-- Uniform expectation on relabellings, used only algebraically. -/
noncomputable def expect (f : G → ℚ) := (∑ g, f g) / Fintype.card G
noncomputable def avg (f : Edge → ℚ) (e : Edge) := expect (fun g ↦ f (move g e))

theorem expect_mono {f h : G → ℚ} (hl : ∀ g, f g ≤ h g) : expect f ≤ expect h :=
  div_le_div_of_nonneg_right (sum_le_sum fun g _ ↦ hl g) (Nat.cast_nonneg _)
@[simp] theorem expect_const (q : ℚ) : expect (fun _ ↦ q) = q := by
  have h : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [expect, h, mul_div_cancel_left₀]
@[simp] theorem expect_add (f h : G → ℚ) : expect (fun g ↦ f g + h g) = expect f + expect h := by
  simp [expect,sum_add_distrib,add_div]

theorem avg_move (g : G) (f : Edge → ℚ) (e : Edge) : avg f (move g e) = avg f e := by
  unfold avg expect; congr 1
  calc _ = ∑ t : G, f (move ((Equiv.mulRight g) t) e) := by simp only [move,map_map]; rfl
       _ = _ := Equiv.sum_comp (Equiv.mulRight g) (fun t ↦ f (move t e))

theorem avg_key {e d : Edge} (h : key e = key d) (f : Edge → ℚ) : avg f e = avg f d := by
  obtain ⟨g,rfl⟩ := transport h
  exact (avg_move g f e).symm

end Erdos1020.Local4
