import Submission.Erdos713.CleanCell

/-! # Removing local near-mark conflicts

A pin is an oriented edge from the extra center to one of the two wings of a
cell. A cell is removed if either endpoint is near an item marked at either
pin. The cost of this restriction follows from the clean pin marginal.
-/
namespace E713.Wedge
open Finset
open scoped Classical
noncomputable section
variable {V W R : Type*} [Fintype V]

def mass [Fintype R] (P : V → V → R → ℝ) (a b : V) : ℝ := ∑ l, P a b l

def pinBan (pin : V → V → Finset W) (near : W → Finset V) (x u : V) : Finset V :=
  (pin x u).biUnion near

omit [Fintype V] in
lemma pinBan_card (pin : V → V → Finset W) (near : W → Finset V) {ℓ B : ℕ}
    (hp : ∀ x u, (pin x u).card ≤ ℓ) (hn : ∀ w, (near w).card ≤ B) (x u : V) :
    (pinBan pin near x u).card ≤ ℓ * B := by
  calc
    _ ≤ ∑ w ∈ pin x u, (near w).card := card_biUnion_le
    _ ≤ ∑ _w ∈ pin x u, B := sum_le_sum (fun w _ => hn w)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right B (hp x u)

/-- All marked objects of the two pins avoid both neighboring endpoints. -/
def safeRoles (pin : V → V → Finset W) (near : W → Finset V) (a b : V) (l : V × V × V) : Prop :=
  ∀ w ∈ pin l.2.2 l.1 ∪ pin l.2.2 l.2.1, a ∉ near w ∧ b ∉ near w

omit [Fintype V] in
lemma safeRoles_iff (pin : V → V → Finset W) (near : W → Finset V) (a b u v x : V) :
    safeRoles pin near a b (u,v,x) ↔
    a ∉ pinBan pin near x u ∧ b ∉ pinBan pin near x u ∧
    a ∉ pinBan pin near x v ∧ b ∉ pinBan pin near x v := by
  simp only [safeRoles,pinBan,mem_biUnion,mem_union]
  constructor
  · intro h
    exact ⟨fun ⟨w,hp,hw⟩ => (h w (.inl hp)).1 hw, fun ⟨w,hp,hw⟩ => (h w (.inl hp)).2 hw,
      fun ⟨w,hp,hw⟩ => (h w (.inr hp)).1 hw,fun ⟨w,hp,hw⟩ => (h w (.inr hp)).2 hw⟩
  · rintro ⟨h1,h2,h3,h4⟩ w (hw | hw)
    · exact ⟨fun h => h1 ⟨w,hw,h⟩, fun h => h2 ⟨w,hw,h⟩⟩
    · exact ⟨fun h => h3 ⟨w,hw,h⟩, fun h => h4 ⟨w,hw,h⟩⟩

/-- Near-safe unnormalized weight. -/
def strongWeight (D : SimpleGraph V) (K : ℕ) (pin : V → V → Finset W) (near : W → Finset V)
    (a b u v x : V) : ℝ :=
  if safeRoles pin near a b (u,v,x) then cleanWeight D K a b u v x else 0

/-- Near-safe degree-normalized record kernel. -/
def strongRecord (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V → V → Finset W) (near : W → Finset V)
    (a b : V) (l : V × V × V) : ℝ :=
  if safeRoles pin near a b l then recordWt D K Δ a b l else 0

lemma strongRecord_weight (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V → V → Finset W) (near : W → Finset V)
    (a b u v x : V) : strongRecord D K Δ pin near a b (u,v,x) = strongWeight D K pin near a b u v x / Δ^2 := by
  unfold strongRecord strongWeight recordWt; split <;> simp

lemma strongWeight_nonneg (D : SimpleGraph V) (K : ℕ) (pin : V → V → Finset W) (near : W → Finset V)
    (a b u v x : V) : 0 ≤ strongWeight D K pin near a b u v x := by
  unfold strongWeight; split <;> simp [cleanWeight_nonneg]

lemma strongRecord_nonneg (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V → V → Finset W) (near : W → Finset V)
    (a b : V) (l : V × V × V) : 0 ≤ strongRecord D K Δ pin near a b l := by
  obtain ⟨u,v,x⟩ := l
  rw [strongRecord_weight]; exact div_nonneg (strongWeight_nonneg ..) (sq_nonneg _)

lemma strongRecord_le (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V → V → Finset W) (near : W → Finset V)
    (a b : V) (l : V × V × V) : strongRecord D K Δ pin near a b l ≤ recordWt D K Δ a b l := by
  unfold strongRecord; split
  · rfl
  · exact div_nonneg (cleanWeight_nonneg ..) (sq_nonneg _)

lemma strongPair_le (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V → V → Finset W) (near : W → Finset V)
    (a b : V) : mass (strongRecord D K Δ pin near) a b ≤ ∑ u, adjWeight D Δ a u * adjWeight D Δ u b :=
  (sum_le_sum (fun l _ => strongRecord_le D K Δ pin near a b l)).trans (recordPair_le ..)

lemma strongRecord_support (D : SimpleGraph V) {K : ℕ} {Δ : ℝ} {pin : V → V → Finset W} {near : W → Finset V}
    {a b u v x : V} (h : 0 < strongRecord D K Δ pin near a b (u,v,x)) :
    CellShape D K a b u v x ∧ safeRoles pin near a b (u,v,x) := by
  dsimp only [strongRecord] at h
  split at h
  · rename_i hg
    have hc : 0 < cleanWeight D K a b u v x := by
      by_contra! hn
      exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn (sq_nonneg _))) h
    exact ⟨shape_of_cleanWeight_pos D hc,hg⟩
  · simp at h

private def total₅ (f : V → V → V → V → V → ℝ) : ℝ := ∑ a, ∑ b, ∑ u, ∑ v, ∑ x, f a b u v x

private lemma total_mono {f g : V → V → V → V → V → ℝ} (h : ∀ a b u v x, f a b u v x ≤ g a b u v x) :
    total₅ f ≤ total₅ g :=
  sum_le_sum (fun a _ => sum_le_sum (fun b _ => sum_le_sum (fun u _ => sum_le_sum (fun v _ => sum_le_sum (fun x _ => h a b u v x)))))

private lemma total_add (f g : V → V → V → V → V → ℝ) :
    total₅ (fun a b u v x => f a b u v x + g a b u v x) = total₅ f + total₅ g := by
  simp only [total₅,sum_add_distrib]

private lemma total_sub (f g : V → V → V → V → V → ℝ) :
    total₅ (fun a b u v x => f a b u v x - g a b u v x) = total₅ f - total₅ g := by
  simp only [total₅,sum_sub_distrib]

private lemma total_ab (f : V → V → V → V → V → ℝ) : total₅ (fun a b u v x => f b a u v x) = total₅ f := sum_comm

private lemma total_uv (f : V → V → V → V → V → ℝ) : total₅ (fun a b u v x => f a b v u x) = total₅ f :=
  sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => sum_comm))

-- Variable order a,b,u,v,x to x,u,a,b,v, exposing the pin marginal.
private lemma total_pin (f : V → V → V → V → V → ℝ) :
    total₅ f = ∑ x, ∑ u, ∑ a, ∑ b, ∑ v, f a b u v x := by
  calc
    _ = ∑ a, ∑ b, ∑ u, ∑ x, ∑ v, f a b u v x :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a, ∑ b, ∑ x, ∑ u, ∑ v, f a b u v x :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a, ∑ x, ∑ b, ∑ u, ∑ v, f a b u v x := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ x, ∑ a, ∑ b, ∑ u, ∑ v, f a b u v x := sum_comm
    _ = ∑ x, ∑ a, ∑ u, ∑ b, ∑ v, f a b u v x := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

private def firstHit (D : SimpleGraph V) (K : ℕ) (ban : V → V → Finset V) (a b u v x : V) : ℝ :=
  if a ∈ ban x u then cleanWeight D K a b u v x else 0

lemma one_pin_loss (D : SimpleGraph V) (K : ℕ) (ban : V → V → Finset V) {L : ℕ}
    (hban : ∀ x u, (ban x u).card ≤ L) :
    (∑ a, ∑ b, ∑ u, ∑ v, ∑ x, if a ∈ ban x u then cleanWeight D K a b u v x else 0) ≤
      ((2 * D.edgeFinset.card : ℕ) : ℝ) * (L * K : ℕ) := by
  change total₅ (firstHit D K ban) ≤ _
  rw [total_pin]
  have hpair (x u) :
      (∑ a, ∑ b, ∑ v, firstHit D K ban a b u v x) ≤ ind D u x * (L*K : ℕ) := by
    calc
      _ ≤ ∑ a, (if a ∈ ban x u then ind D u x * K else 0) := by
        refine sum_le_sum (fun a _ => ?_)
        by_cases ha : a ∈ ban x u
        · simp only [firstHit,ha,if_true]
          apply (clean_center_marginal D K a u x).trans
          have h := mul_le_mul_of_nonneg_right (ind_le_one D a u) (ind_nonneg D u x)
          rw [one_mul] at h
          exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
        · simp [firstHit,ha]
      _ = (ban x u).card * (ind D u x * K) := by
        simp only [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
      _ ≤ L * (ind D u x * K) := mul_le_mul_of_nonneg_right (by exact_mod_cast hban x u)
        (mul_nonneg (ind_nonneg ..) (Nat.cast_nonneg _))
      _ = _ := by push_cast; ring
  calc
    _ ≤ ∑ x, ∑ u, ind D u x * (L*K : ℕ) := sum_le_sum fun x _ => sum_le_sum fun u _ => hpair x u
    _ = _ := by
      simp_rw [←Finset.sum_mul,ind_comm D _ _, sum_ind]
      rw [←Nat.cast_sum, D.sum_degrees_eq_twice_card_edges]

private lemma strong_loss_union (D : SimpleGraph V) (K : ℕ) (pin : V → V → Finset W)
    (near : W → Finset V) (a b u v x : V) :
    cleanWeight D K a b u v x - strongWeight D K pin near a b u v x ≤
      firstHit D K (pinBan pin near) a b u v x + firstHit D K (pinBan pin near) b a u v x +
      firstHit D K (pinBan pin near) a b v u x + firstHit D K (pinBan pin near) b a v u x := by
  let f := pinBan pin near
  have h := cleanWeight_nonneg D K a b u v x
  unfold firstHit strongWeight
  rw [safeRoles_iff,cleanWeight_swap_ab D K b a u v,cleanWeight_swap_uv D K a b v u,
    cleanWeight_swap_ab D K b a v u, cleanWeight_swap_uv D K a b v u]
  by_cases h1 : a ∈ f x u <;> by_cases h2 : b ∈ f x u <;>
    by_cases h3 : a ∈ f x v <;> by_cases h4 : b ∈ f x v <;>
    simp only [f] at h1 h2 h3 h4 <;> simp_all
  linarith

/-- Unscaled strong mass. -/
def strongMass (D : SimpleGraph V) (K : ℕ) (pin : V → V → Finset W) (near : W → Finset V) : ℝ :=
  ∑ a, ∑ b, ∑ u, ∑ v, ∑ x, strongWeight D K pin near a b u v x

lemma strong_loss (D : SimpleGraph V) (K : ℕ) (pin : V → V → Finset W) (near : W → Finset V)
    {ℓ B : ℕ} (hp : ∀ x u, (pin x u).card ≤ ℓ) (hn : ∀ w, (near w).card ≤ B) :
    cleanMass D K - strongMass D K pin near ≤
      ((2 * D.edgeFinset.card : ℕ) : ℝ) * (4*(ℓ*B)*K : ℕ) := by
  let g := firstHit D K (pinBan pin near)
  have h := total_mono (strong_loss_union D K pin near)
  change total₅ (fun a b u v x => cleanWeight D K a b u v x - strongWeight D K pin near a b u v x) ≤
    total₅ (fun a b u v x => g a b u v x + g b a u v x + g a b v u x + g b a v u x) at h
  rw [total_sub, total_add,total_add,total_add,total_ab g,total_uv g,total_ab (fun a b u v x => g a b v u x),total_uv g] at h
  have h1 : total₅ g ≤ ((2 * D.edgeFinset.card : ℕ) : ℝ) * ((ℓ*B)*K : ℕ) :=
    one_pin_loss D K _ (pinBan_card _ _ hp hn)
  change total₅ (cleanWeight D K) - total₅ (strongWeight D K pin near) ≤ _
  push_cast at h1 ⊢; linarith only [h,h1]

lemma strongRecord_swap_ab (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V → V → Finset W) (near : W → Finset V)
    (a b : V) (l : V × V × V) : strongRecord D K Δ pin near a b l = strongRecord D K Δ pin near b a l := by
  obtain ⟨u,v,x⟩ := l
  have hd : safeRoles pin near a b (u,v,x) ↔ safeRoles pin near b a (u,v,x) := by simp_rw [safeRoles_iff]; tauto
  unfold strongRecord recordWt; rw [hd,cleanWeight_swap_ab]

lemma strongRecord_swap_uv (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V → V → Finset W) (near : W → Finset V)
    (a b u v x : V) : strongRecord D K Δ pin near a b (u,v,x) = strongRecord D K Δ pin near a b (v,u,x) := by
  have hd : safeRoles pin near a b (u,v,x) ↔ safeRoles pin near a b (v,u,x) := by simp_rw [safeRoles_iff]; tauto
  unfold strongRecord recordWt; rw [hd,cleanWeight_swap_uv]

lemma mass_strong_nonneg (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V → V → Finset W) (near : W → Finset V)
    (a b : V) : 0 ≤ mass (strongRecord D K Δ pin near) a b := sum_nonneg fun _ _ => strongRecord_nonneg ..

lemma mass_strong_swap (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V → V → Finset W) (near : W → Finset V)
    (a b : V) : mass (strongRecord D K Δ pin near) a b = mass (strongRecord D K Δ pin near) b a :=
  sum_congr rfl fun l _ => strongRecord_swap_ab D K Δ pin near a b l

lemma strong_pin_marginal (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V → V → Finset W) (near : W → Finset V)
    (A U : Bool) (a u x : V) :
    (∑ b, ∑ v, let o := cardOrder A U a b u v x
      strongRecord D K Δ pin near o.1 o.2.1 (o.2.2.1,o.2.2.2.1,o.2.2.2.2)) ≤
      K * adjWeight D Δ a u * adjWeight D Δ u x := by
  apply le_trans _ (pin_marginal D K Δ A U a u x)
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => strongRecord_le ..

lemma normal_mark_loss [Nonempty V] (D : SimpleGraph V) (K : ℕ) {Δ : ℝ} (pin : V → V → Finset W)
    (near : W → Finset V) {ℓ B : ℕ} (hp : ∀ x u, (pin x u).card ≤ ℓ) (hn : ∀ w, (near w).card ≤ B)
    (hΔ : ∀ u, (D.degree u : ℝ) ≤ Δ) (hpos : 0 < Δ) :
    (cleanMass D K - strongMass D K pin near) / ((Fintype.card V : ℝ)*Δ^2) ≤
      ((4*K*ℓ*B : ℕ) : ℝ) / Δ := by
  apply (div_le_iff₀ (mul_pos (show (0:ℝ) < Fintype.card V by positivity) (sq_pos_of_pos hpos))).mpr
  calc
    _ ≤ ((2 * D.edgeFinset.card : ℕ) : ℝ) * (4*(ℓ*B)*K : ℕ) := strong_loss D K pin near hp hn
    _ ≤ (Fintype.card V * Δ) * (4*(ℓ*B)*K : ℕ) :=
      mul_le_mul_of_nonneg_right (twice_edges_le D hΔ) (Nat.cast_nonneg _)
    _ = _ := by push_cast; field_simp [hpos.ne']

lemma normal_strong_loss [Nonempty V] (D : SimpleGraph V) {r K J : ℕ} {Δ : ℝ}
    (H : HasBoundedCovers D r) (hK : r+1 ≤ K) (pin : V → V → Finset W) (near : W → Finset V)
    {ℓ B : ℕ} (hp : ∀ x u, (pin x u).card ≤ ℓ) (hn : ∀ w, (near w).card ≤ B)
    (hΔ : ∀ u, (D.degree u : ℝ) ≤ Δ) (hpos : 0 < Δ) :
    (wedgeMass D - strongMass D K pin near) / ((Fintype.card V : ℝ)*Δ^2) ≤
      ((1+r+r*J : ℕ) : ℝ)/Δ + Fintype.card V/Δ^2 + centerFrac r J + ((4*K*ℓ*B : ℕ) : ℝ)/Δ := by
  have h1 := normal_mark_loss D K pin near hp hn hΔ hpos
  have h2 := normal_clean_loss (J := J) D H hK hΔ hpos
  simp only [sub_div] at h1 h2 ⊢
  linarith only [h1,h2]

lemma sum_strongPair (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V → V → Finset W) (near : W → Finset V) :
    (∑ a, ∑ b, mass (strongRecord D K Δ pin near) a b) = strongMass D K pin near / Δ^2 := by
  simp only [mass, Fintype.sum_prod_type, strongRecord_weight, ←sum_div, strongMass]

lemma sum_squared_pair (D : SimpleGraph V) (Δ : ℝ) :
    (∑ a, ∑ b, ∑ u, adjWeight D Δ a u * adjWeight D Δ u b) = wedgeMass D / Δ^2 := by
  simp only [adjWeight, ←mul_div_mul_comm, ←sq, ←sum_div, base, wedgeMass]
  congr 1
  exact sum_congr rfl (fun _ _ => sum_comm)

/-- Average entrywise loss of the scaled record mass from the two-step
    adjacency kernel. -/
lemma record_deficit [Nonempty V] (D : SimpleGraph V) {r K J : ℕ} {Δ : ℝ}
    (H : HasBoundedCovers D r) (hK : r+1 ≤ K) (pin : V → V → Finset W) (near : W → Finset V)
    {ℓ B : ℕ} (hp : ∀ x u, (pin x u).card ≤ ℓ) (hn : ∀ w, (near w).card ≤ B)
    (hΔ : ∀ u, (D.degree u : ℝ) ≤ Δ) (hpos : 0 < Δ) :
    (∑ a, ∑ b, ((∑ u, adjWeight D Δ a u * adjWeight D Δ u b) - mass (strongRecord D K Δ pin near) a b)) /
        Fintype.card V ≤ ((1+r+r*J : ℕ) : ℝ)/Δ + Fintype.card V/Δ^2 + centerFrac r J + ((4*K*ℓ*B : ℕ) : ℝ)/Δ := by
  simp only [sum_sub_distrib,sum_squared_pair,sum_strongPair, ←sub_div, div_div, mul_comm (Δ^2)]
  exact normal_strong_loss D H hK pin near hp hn hΔ hpos

end
end E713.Wedge
