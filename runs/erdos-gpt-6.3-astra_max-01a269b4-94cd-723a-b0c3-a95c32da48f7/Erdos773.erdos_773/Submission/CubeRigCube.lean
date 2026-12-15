import Submission.Lists

/-! # Finding cubes inside a dense sequence of coefficient sets

For a short step, translate by successive integers. For a long step, translate by
successive multiples of `R/k`, using a moderate `k` in both cases. The points
which do not overlap any of their next `k` translates pack disjointly.
-/

noncomputable section
open Filter Finset
namespace E773.CubeRig

abbrev Z := ℕ → ℤ

private def shift (s : Finset ℤ) (t : ℕ) := s.filter fun x => x + (t : ℤ) ∈ s

private theorem overlap {s : Finset ℤ} {r k a : ℕ} (hr : 0 < r) (hs : s ⊆ bs (4*r))
    (hk : 0 < k) (hka : k*a ≤ r) (hd : 22*r ≤ k*s.card) :
    ∃ j ∈ Icc 1 k, s.card ≤ 2*k * (shift s (j*a)).card := by
  let J := Icc 1 k
  let T := J.biUnion fun j => shift s (j*a)
  let X := s \ T
  have hx {x : ℤ} (h : x ∈ X) := (mem_sdiff.mp h).1
  -- Distinct translates of X are disjoint.
  have key {u v : ℕ} {x y : ℤ} (hu : u < k) (hx' : x ∈ X) (hy' : y ∈ X)
      (he : x + ↑(u*a) = y + ↑(v*a)) : u ≤ v := by
    by_contra! hv
    have h : u-v ∈ J := mem_Icc.mpr ⟨by omega, by omega⟩
    apply (mem_sdiff.mp hx').2
    refine mem_biUnion.mpr ⟨_, h, mem_filter.mpr ⟨hx hx', ?_⟩⟩
    rw [Nat.sub_mul, Nat.cast_sub (Nat.mul_le_mul_right _ hv.le),
      show x + ((↑(u*a) : ℤ) - ↑(v*a)) = y by omega]
    exact hx hy'
  have pack : k * X.card ≤ 11*r := by
    have h : (range k ×ˢ X).card ≤ (bs (5*r)).card := by
      apply card_le_card_of_injOn (fun p : ℕ × ℤ => p.2 + ↑(p.1*a))
      · rintro ⟨u,x⟩ h
        obtain ⟨hu, hx'⟩ := mem_product.mp h
        have := mem_bs_bounds.mp (hs (hx hx'))
        have : u*a ≤ r := (Nat.mul_le_mul_right _ (mem_range.mp hu).le).trans hka
        apply mem_bs_bounds.mpr
        dsimp only
        omega
      · rintro ⟨u,x⟩ h ⟨v,y⟩ g he
        obtain ⟨hu, hx'⟩ := mem_product.mp h
        obtain ⟨hv, hy'⟩ := mem_product.mp g
        have huv := le_antisymm (key (mem_range.mp hu) hx' hy' he)
          (key (mem_range.mp hv) hy' hx' he.symm)
        dsimp only at huv he
        subst v
        exact Prod.ext rfl (add_right_cancel he)
    rw [card_product, card_range, card_bs] at h
    omega
  obtain ⟨j, hj, hm⟩ := J.exists_max_image (fun j => (shift s (j*a)).card)
    ⟨1, mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  refine ⟨j, hj, ?_⟩
  have hT : T.card ≤ k * (shift s (j*a)).card := by
    simpa [J] using card_biUnion_le_card_mul J (fun u => shift s (u*a)) _ hm
  have hcount : s.card ≤ X.card + k * (shift s (j*a)).card := by
    have h := card_le_card (show s ⊆ X ∪ T from fun x hx' => mem_union.mpr <|
      or_iff_not_imp_right.mpr fun h => mem_sdiff.mpr ⟨hx', h⟩)
    exact h.trans ((card_union_le _ _).trans (Nat.add_le_add_left hT _))
  have h := Nat.mul_le_mul_left k hcount
  rw [Nat.mul_add] at h
  apply Nat.le_of_mul_le_mul_left _ hk
  rw [Nat.mul_assoc 2, Nat.mul_left_comm k 2]
  omega

private theorem overlap_at (long : Bool) {s : Finset ℤ} {r k : ℕ} (hr : 0 < r)
    (hs : s ⊆ bs (4*r)) (hd : 22*r ≤ k*s.card) (hk : k ≤ r) :
    ∃ t : ℕ, (0 < t ∧ t ≤ r) ∧ s.card ≤ 2*k * (shift s t).card ∧
      (long = false → t ≤ k) ∧ (long = true → r ≤ 2*k*t) := by
  have hk' : 0 < k := Nat.pos_of_ne_zero fun e => by rw [e, zero_mul] at hd; omega
  let a := if long then r/k else 1
  have ha : 0 < a := by unfold a; split; exact Nat.div_pos hk hk'; decide
  have hka : k*a ≤ r := by unfold a; split; exact Nat.mul_div_le _ _; simpa
  obtain ⟨j, hj, h⟩ := overlap hr hs hk' hka hd
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  refine ⟨j*a, ⟨Nat.mul_pos hj₁ ha, (Nat.mul_le_mul_right a hj₂).trans hka⟩, h, ?_, ?_⟩
  · intro e
    simpa [a,e] using hj₂
  · intro e
    have hj' : a ≤ j*a := by simpa using Nat.mul_le_mul_right a hj₁
    apply le_trans _ (Nat.mul_le_mul_left (2*k) hj')
    rw [Nat.mul_assoc]
    have hk'' : k ≤ k*a := by simpa using Nat.mul_le_mul_left k ha
    have hm := Nat.mod_add_div r k
    have : a = r/k := by simp [a,e]
    rw [← this] at hm
    have := Nat.mod_lt r hk'
    omega

private def slice (s : Finset ZZ) (r : ℕ) (d : ℤ) :=
  (bs (4*r)).filter fun c => (c,d) ∈ s

private theorem max_slice {s : Finset ZZ} {r : ℕ} (hr : 0 < r) (hs : s ⊆ box (4*r)) :
    ∃ d : ℤ, s.card ≤ 9*r * (slice s r d).card := by
  obtain ⟨d, _, hd⟩ := (bs (4*r)).exists_max_image (fun d => (slice s r d).card)
    ⟨0, zero_mem_bs _⟩
  let T (y : ℤ) := (slice s r y).image fun x => (x,y)
  have h : s ⊆ (bs (4*r)).biUnion T := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_box.mp (hs hxy)
    exact mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hxy⟩,rfl⟩⟩
  refine ⟨d,(card_le_card h).trans ?_⟩
  exact (card_biUnion_le_card_mul _ T (slice s r d).card fun y hy =>
    card_image_le.trans (hd y hy)).trans <| Nat.mul_le_mul_right _ (by rw [card_bs]; omega)

/-- A predicate at both ends of the edge in direction `a`. The Boolean form makes
specializing a cube to any of its coordinate faces definitional. -/
def Edge (a : Z) (P : Z → Prop) (x : Z) := ∀ b : Bool, P (if b then x+a else x)

variable [Scale]

def Thick (P : Z → Prop) : Prop :=
  ∃ s : Dom, rH ≪ₛ sz s ∧ (∀ᶠ i in U, s i ⊆ bs (4*R i)) ∧
    ∀ x : Z, (∀ᶠ i in U, x i ∈ s i) → P x

structure Size (long : Bool) (a : Z) : Prop where
  bounds : ∀ᶠ i in U, 0 < a i ∧ a i ≤ R i
  small : long = false → Mild (vz a)
  large : long = true → rH ≪ₛ vz a

variable {P : Z → Prop}

theorem thick_slice {S : ℕ → Finset ZZ} (hd : qH ≪ₛ sz S)
    (hs : ∀ᶠ i in U, S i ⊆ box (4*R i)) :
    ∃ d : Z, Thick (fun c => ∀ᶠ i in U, (c i,d i) ∈ S i) := by
  obtain ⟨d,h⟩ := ev_ex.mp ((R_pos.and hs).mono fun i hi => max_slice hi.1 hi.2)
  let s : Dom := fun i => slice (S i) (R i) (d i)
  refine ⟨d,s,?_,.of_forall fun _ => filter_subset _ _,
    fun c hc => hc.mono fun _ hi => (mem_filter.mp hi).2⟩
  have he : sz S ≤ 9 * (rH * sz s) := by
    to_ev
    filter_upwards [h] with i hi
    rw [← mul_assoc]
    exact_mod_cast hi
  have hh := (hd.trans (SLe.intro (mild_num 9) (sz_nonneg _) he)).div_right rH
  rwa [qH_eq, sq, mul_div_cancel_right₀ _ rH_pos.ne', mul_div_cancel_left₀ _ rH_pos.ne'] at hh

private theorem choose_k {s : Dom} (hd : rH ≪ₛ sz s) :
    ∃ k : ℕ → ℕ, Mild (vn k) ∧ ∀ᶠ i in U, 22*R i ≤ k i * (s i).card ∧ k i ≤ R i := by
  obtain ⟨b,hb,h⟩ := hd
  rw [abs_of_pos rH_pos, abs_of_nonneg (sz_nonneg _)] at h
  obtain ⟨k,hk,hb'⟩ := mild_majorant ((mild_num 22).mul hb)
  have hle : 22*rH ≤ vn k * sz s := by
    apply le_trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:H) ≤ 22))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hb') (sz_nonneg _)
  refine ⟨k,hk,Eventually.and ?_ (vn_le.mp hk.lt_rH.le)⟩
  filter_upwards [vle.mp hle] with i hi
  change (22 : ℝ) * R i ≤ (k i : ℝ) * (s i).card at hi
  exact_mod_cast hi

theorem Thick.edge (hp : Thick P) (long : Bool) : ∃ a : Z, Size long a ∧ Thick (Edge a P) := by
  obtain ⟨s,hd,hs,hp⟩ := hp
  obtain ⟨k,hk,hk'⟩ := choose_k hd
  obtain ⟨t,ht⟩ := ev_ex.mp (show ∀ᶠ i in U, ∃ t : ℕ,
      (0 < t ∧ t ≤ R i) ∧ (s i).card ≤ 2*k i * (shift (s i) t).card ∧
      (long = false → t ≤ k i) ∧ (long = true → R i ≤ 2*k i*t) from by
    filter_upwards [R_pos,hs,hk'] with i hi hsi hki
    exact overlap_at long hi hsi hki.1 hki.2)
  let a : Z := fun i => t i
  have ha : vz a = vn t := by to_ev; simp [a]
  let S : Dom := fun i => shift (s i) (t i)
  refine ⟨a,⟨?_,?_,?_⟩,S,?_,?_,?_⟩
  · filter_upwards [ht] with i hi
    dsimp only [a]
    exact_mod_cast hi.1
  · intro e
    rw [ha]
    exact hk.mono (vn_nonneg _) (vn_le.mpr (ht.mono fun _ hi => hi.2.2.1 e))
  · intro e
    rw [ha]
    apply SLe.intro ((mild_num 2).mul hk) rH_pos.le
    to_ev
    filter_upwards [ht] with i hi
    exact_mod_cast hi.2.2.2 e
  · apply hd.trans
    apply SLe.intro ((mild_num 2).mul hk) (sz_nonneg _)
    to_ev
    filter_upwards [ht] with i hi
    exact_mod_cast hi.2.1
  · exact hs.mono fun _ hi => (filter_subset _ _).trans hi
  · intro x hx b
    apply hp
    cases b
    · exact hx.mono fun _ hi => (mem_filter.mp hi).1
    · exact hx.mono fun _ hi => (mem_filter.mp hi).2

theorem Thick.some (hp : Thick P) : ∃ x : Z, P x := by
  obtain ⟨s,hd,_,h⟩ := hp
  have hp' := hd.not_tiny not_tiny_rH
  have hpos : 0 < sz s := lt_of_le_of_ne (sz_nonneg _) fun e => hp' (e ▸ tiny_zero)
  have hn : ∀ᶠ i in U, ∃ x, x ∈ s i := (vlt.mp hpos).mono fun _ hi =>
    card_pos.mp (Nat.cast_pos.mp hi)
  obtain ⟨x,hx⟩ := ev_ex.mp hn
  exact ⟨x,h x hx⟩

end E773.CubeRig
