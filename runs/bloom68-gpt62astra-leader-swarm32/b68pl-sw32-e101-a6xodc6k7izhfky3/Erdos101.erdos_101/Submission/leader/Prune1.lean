import FormalConjecturesUtil

/-! Capacity pruning for finite systems of tuples.  This is a combinatorial
component of the density iteration for narrow transverse packets. -/
namespace Erdos101.Prune1
open scoped BigOperators
noncomputable section

variable {I A E : Type*} [Fintype I] [DecidableEq I] [DecidableEq A]

def capacity (S : I → Finset A) : ℝ := Real.sqrt (∏ i, ((S i).card : ℝ))

def degree (v : E → I → A) (T : Finset E) (i : I) (a : A) : ℕ :=
  (T.filter fun e => v e i = a).card

def eraseSlot (S : I → Finset A) (i : I) (a : A) : I → Finset A :=
  Function.update S i ((S i).erase a)

private lemma card_fun_update {α β γ : Type*} [DecidableEq α]
    (f : β → γ) (s : α → β) (i : α) (a : β) :
    (fun j => f (Function.update s i a j)) = Function.update (f ∘ s) i (f a) := by
  funext j; by_cases hj : j = i <;> simp [hj, Function.update, Function.comp]

@[simp] theorem erase_sum_lt (S : I → Finset A) (i : I) (a : A) (ha : a ∈ S i) :
    ∑ j, ((eraseSlot S i a) j).card < ∑ j, (S j).card := by
  have hu := Finset.sum_update_of_mem (Finset.mem_univ i) (fun j => (S j).card) ((S i).erase a).card
  have hs := Finset.sum_update_of_mem (Finset.mem_univ i) (fun j => (S j).card) (S i).card
  have h' := card_fun_update (fun s : Finset A => s.card) S i ((S i).erase a)
  simp [Function.comp_def] at h'; dsimp only [eraseSlot]; rw [Finset.sum_congr rfl (fun j _ => congrFun h' j), hu]
  simpa using (calc
    ((S i).erase a).card + ∑ j ∈ Finset.univ \ {i}, (S j).card < (S i).card + ∑ j ∈ Finset.univ \ {i}, (S j).card := Nat.add_lt_add_right (Finset.card_erase_lt_of_mem ha) _
    _ = ∑ j, (S j).card := by simpa using hs.symm )

theorem cap_erase_drop (S : I → Finset A) (i : I) (a : A) (ha : a ∈ S i) :
    capacity S ≤ 2 * ((S i).card : ℝ) * (capacity S - capacity (eraseSlot S i a)) := by
  let f := fun j => ((S j).card : ℝ)
  let N := f i
  let N' : ℝ := ((S i).erase a).card
  let k : ℝ := ∏ j ∈ Finset.univ \ {i}, f j
  have hn : N' + 1 = N := by dsimp [N', N, f]; exact_mod_cast Finset.card_erase_add_one ha
  have hn' : 0 ≤ N' := Nat.cast_nonneg _
  have hN : 0 < N := by linarith
  have hk : 0 ≤ k := Finset.prod_nonneg fun j _ => Nat.cast_nonneg _
  have hu := Finset.prod_update_of_mem (Finset.mem_univ i) f N'
  have h := Finset.prod_update_of_mem (Finset.mem_univ i) f N
  have hs : ∏ j, f j = N * k := by simpa [N, k] using h
  let S' := eraseSlot S i a
  have h' := card_fun_update (fun s : Finset A => (s.card : ℝ)) S i ((S i).erase a)
  have hs' : ∏ j, ((S' j).card : ℝ) = N' * k := by
    exact (Finset.prod_congr rfl (fun j _ => congrFun h' j)).trans hu
  let V := capacity S
  let W := capacity S'
  have hV : V^2 = N*k := by change (Real.sqrt (∏ j, f j))^2 = N*k; rw [hs, Real.sq_sqrt (mul_nonneg hN.le hk)]
  have hW : W^2 = N'*k := by change (Real.sqrt (∏ j, ((S' j).card : ℝ)))^2 = N'*k; rw [hs', Real.sq_sqrt (mul_nonneg hn' hk)]
  have hv : 0 ≤ V := Real.sqrt_nonneg _
  have hw : 0 ≤ W := Real.sqrt_nonneg _
  have hwv : W ≤ V := by nlinarith [mul_nonneg (sub_nonneg.mpr (show N' ≤ N by linarith)) hk, sq_nonneg (V-W)]
  change V ≤ 2 * N * (V-W)
  rcases hv.eq_or_lt with hzero|hv
  · have : W = 0 := by linarith
    simp [←hzero, this]
  apply (mul_le_mul_iff_left₀ hv).mp
  nlinarith only [hV, hW, hn, show N*(V-W)^2 ≥ 0 from mul_nonneg hN.le (sq_nonneg _),
      show N*(V^2-W^2)=V^2 by rw [hV,hW,←hn];ring]

def Supported (v : E → I → A) (T : Finset E) (S : I → Finset A) : Prop :=
  ∀ e ∈ T, ∀ i, v e i ∈ S i

def GoodCore (v : E → I → A) (T : Finset E) (S : I → Finset A) (t : ℝ) : Prop :=
  ∀ i, ∀ a ∈ S i, t * capacity S ≤ (degree v T i a : ℝ) * (S i).card

/-- Remove vertices below the density-relative minimum degree.  The budget is
proportional to the *decrease* in capacity, so it telescopes over a tree. -/
theorem prune (v : E → I → A) (T : Finset E) (S : I → Finset A) (t : ℝ)
    (ht : 0 ≤ t) (hsup : Supported v T S) :
    ∃ S' : I → Finset A, ∃ T' ⊆ T,
      (∀ i, S' i ⊆ S i) ∧ Supported v T' S' ∧ GoodCore v T' S' t ∧
      (T.card : ℝ) - T'.card ≤ 2 * t * (capacity S - capacity S') := by
  classical
  by_cases done : GoodCore v T S t
  · exact ⟨S,T,fun _ h => h,fun _ _ h => h,hsup,done,by simp⟩
  simp only [GoodCore, not_forall, not_le, exists_prop] at done
  obtain ⟨i,a,ha,hdeg⟩ := done
  let S' := eraseSlot S i a
  let T' := T.filter (fun e => v e i ≠ a)
  have hT : T' ⊆ T := Finset.filter_subset _ _
  have hS : ∀ j, S' j ⊆ S j := by
    intro j; by_cases hj : j = i
    · subst j; simpa [S',eraseSlot] using (Finset.erase_subset a (S i))
    simp [S',eraseSlot, Function.update_of_ne hj]
  have hs' : Supported v T' S' := by
    intro e he j
    have ⟨he,hv⟩ := Finset.mem_filter.mp he
    by_cases hj : j=i
    · subst j; simpa [S',eraseSlot] using And.intro hv (hsup e he i)
    simp [S',eraseSlot, Function.update_of_ne hj, hsup e he j]
  obtain ⟨Sf,Tf,hTf,hSf,supf,goodf,lossf⟩ := prune v T' S' t ht hs'
  refine ⟨Sf,Tf,hTf.trans hT,fun j => (hSf j).trans (hS j),supf,goodf,?_⟩
  have hcnt := T.card_filter_add_card_filter_not (fun e => v e i = a)
  have hcnt' : (degree v T i a : ℝ) + T'.card = T.card := by exact_mod_cast hcnt
  have hloss := mul_le_mul_of_nonneg_left (cap_erase_drop S i a ha) ht
  have hpos : (0 : ℝ) < (S i).card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a,ha⟩)
  have hstep : (degree v T i a : ℝ) ≤ 2*t*(capacity S-capacity S') := by
    apply (mul_le_mul_iff_left₀ hpos).mp
    nlinarith only [hdeg, hloss]
  linarith
termination_by ∑ j, (S j).card
decreasing_by apply erase_sum_lt _ _ _ ha


omit [DecidableEq I] in
/-- Summing the minimum-degree inequality in any one nonempty slot recovers the
node density lower bound. -/
theorem density_of_goodCore (v : E → I → A) {T : Finset E} {S : I → Finset A} {t : ℝ}
    (h : GoodCore v T S t) (hs : Supported v T S) {i : I} (hi : (S i).Nonempty) :
    t * capacity S ≤ T.card := by
  have hI := Finset.sum_le_sum fun a ha => h i a ha
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Nat.cast_sum] at hI
  have hf : (T : Set E).MapsTo (fun e => v e i) (S i) := fun e he => hs e he i
  have hcnt : T.card = ∑ a ∈ S i, degree v T i a := Finset.card_eq_sum_card_fiberwise hf
  rw [← hcnt, mul_comm ((S i).card:ℝ) (t * capacity S)] at hI
  exact (mul_le_mul_iff_left₀ (show (0:ℝ) < (S i).card by exact_mod_cast Finset.card_pos.mpr hi)).mp hI

omit [Fintype I] [DecidableEq I] in
/-- Simple-pair projections bound the size of a tuple set by the product of
any two participating populations. -/
lemma edge_le_pair (v : E → I → A) {T : Finset E} {S : I → Finset A}
    (hs : Supported v T S) {i j : I}
    (hinj : Set.InjOn (fun e => (v e i,v e j)) (T : Set E)) :
    T.card ≤ (S i).card * (S j).card := by
  have him : T.image (fun e => (v e i,v e j)) ⊆ S i ×ˢ S j := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨hs e he i,hs e he j⟩
  simpa only [Finset.card_image_of_injOn hinj, Finset.card_product] using Finset.card_le_card him

/-- In four parts, a simple system of relative density `t` has its smallest
part at least `t²` times its largest.  The cancellation is valid for any two
parts, without choosing or sorting the middle populations. -/
theorem part_sizes (v : E → Fin 4 → A) {T : Finset E} {S : Fin 4 → Finset A} {t : ℝ}
    (hs : Supported v T S) (good : GoodCore v T S t) (hne : T.Nonempty)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hp : ∀ i j : Fin 4, i ≠ j → Set.InjOn (fun e => (v e i,v e j)) (T : Set E)) :
    ∀ i j, t^2 * (S j).card ≤ (S i).card := by
  classical
  let n (i : Fin 4) : ℝ := (S i).card
  let m : ℝ := T.card
  have hn (i : Fin 4) : 0 < n i := by
    obtain ⟨e,he⟩ := hne
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v e i,hs e he i⟩)
  have hm : 0 < m := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have h0 : 0 ≤ capacity S := Real.sqrt_nonneg _
  have hc : t * capacity S ≤ m := by
    apply density_of_goodCore v good hs (i:=0)
    obtain ⟨e,he⟩ := hne; exact ⟨_, hs e he 0⟩
  have hs2 := mul_self_le_mul_self (mul_nonneg ht h0) hc
  have hcap : capacity S ^ 2 = ∏ j, n j := Real.sq_sqrt (Finset.prod_nonneg fun j _ => (hn j).le)
  have haux : t^2 * (∏ j, n j) ≤ m^2 := by rw [← hcap]; nlinarith only [hs2]
  have paux {i j : Fin 4} (h : i ≠ j) : m ≤ n i * n j := by dsimp [m, n]; exact_mod_cast edge_le_pair v hs (hp i j h)
  intro i j
  change t^2 * n j ≤ n i
  by_cases h : i=j
  · subst j; nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ ht ht1 (n:=2)) (hn i).le]
  suffices hh : ∃ k l : Fin 4, i ≠ k ∧ i ≠ l ∧ (∏ j, n j) = n i * n j * n k * n l by
    obtain ⟨k,l,hk,hl,heq⟩ := hh
    rw [heq] at haux
    have hm2 := mul_le_mul (paux hk) (paux hl) hm.le (mul_pos (hn i) (hn k)).le
    apply (mul_le_mul_iff_left₀ (mul_pos (mul_pos (hn i) (hn k)) (hn l))).mp
    nlinarith only [haux, hm2]
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact ⟨2,3,by decide,by decide,by change (∏ t, n t) = n 0 * n 1 * n 2 * n 3; rw [Fin.prod_univ_four]⟩
  · exact ⟨1,3,by decide,by decide,by change (∏ t, n t) = n 0 * n 2 * n 1 * n 3; rw [Fin.prod_univ_four]; ac_rfl⟩
  · exact ⟨1,2,by decide,by decide,by change (∏ t, n t) = n 0 * n 3 * n 1 * n 2; rw [Fin.prod_univ_four]; ac_rfl⟩
  · exact ⟨2,3,by decide,by decide,by change (∏ t, n t) = n 1 * n 0 * n 2 * n 3; rw [Fin.prod_univ_four]; ac_rfl⟩
  · exact (h rfl).elim
  · exact ⟨0,3,by decide,by decide,by change (∏ t, n t) = n 1 * n 2 * n 0 * n 3; rw [Fin.prod_univ_four]; ac_rfl⟩
  · exact ⟨0,2,by decide,by decide,by change (∏ t, n t) = n 1 * n 3 * n 0 * n 2; rw [Fin.prod_univ_four]; ac_rfl⟩
  · exact ⟨1,3,by decide,by decide,by change (∏ t, n t) = n 2 * n 0 * n 1 * n 3; rw [Fin.prod_univ_four]; ac_rfl⟩
  · exact ⟨0,3,by decide,by decide,by change (∏ t, n t) = n 2 * n 1 * n 0 * n 3; rw [Fin.prod_univ_four]; ac_rfl⟩
  · exact (h rfl).elim
  · exact ⟨0,1,by decide,by decide,by change (∏ t, n t) = n 2 * n 3 * n 0 * n 1; rw [Fin.prod_univ_four]; ac_rfl⟩
  · exact ⟨1,2,by decide,by decide,by change (∏ t, n t) = n 3 * n 0 * n 1 * n 2; rw [Fin.prod_univ_four]; ac_rfl⟩
  · exact ⟨0,2,by decide,by decide,by change (∏ t, n t) = n 3 * n 1 * n 0 * n 2; rw [Fin.prod_univ_four]; ac_rfl⟩
  · exact ⟨0,1,by decide,by decide,by change (∏ t, n t) = n 3 * n 2 * n 0 * n 1; rw [Fin.prod_univ_four]; ac_rfl⟩
  · exact (h rfl).elim

/-- After pruning, every surviving vertex has degree at least `t^5` times the
largest part size. -/
theorem degree_core (v : E → Fin 4 → A) {T : Finset E} {S : Fin 4 → Finset A} {t : ℝ}
    (hs : Supported v T S) (good : GoodCore v T S t) (hne : T.Nonempty)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hp : ∀ i j : Fin 4, i ≠ j → Set.InjOn (fun e => (v e i,v e j)) (T : Set E))
    {j : Fin 4} (hmax : ∀ i, (S i).card ≤ (S j).card) :
    ∀ i, ∀ a ∈ S i, t^5 * (S j).card ≤ degree v T i a := by
  intro i a ha
  let n : ℝ := (S j).card
  have hn : 0 < n := by
    obtain ⟨e,he⟩ := hne
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,hs e he j⟩)
  have hsizes := part_sizes v hs good hne ht ht1 hp
  have hprod := Finset.prod_le_prod (s:=Finset.univ)
    (f:=fun (_ : Fin 4) => t^2*n) (g:=fun i => ((S i).card : ℝ))
    (fun _ _ => mul_nonneg (sq_nonneg t) hn.le) (fun i _ => hsizes i j)
  have hprod' : (t^2*n)^4 ≤ ∏ i, ((S i).card : ℝ) := by simpa using hprod
  have hV : t^4 * n^2 ≤ capacity S := by
    rw [capacity, Real.le_sqrt (by positivity) (Finset.prod_nonneg fun k _ => Nat.cast_nonneg _)]
    calc (t^4 * n^2)^2 = (t^2*n)^4 := by ring
         _ ≤ _ := hprod'
  have hI := good i a ha
  have hm : ((S i).card : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hmax i
  have hd : (0:ℝ) ≤ degree v T i a := Nat.cast_nonneg _
  apply (mul_le_mul_iff_left₀ hn).mp
  nlinarith only [mul_le_mul_of_nonneg_left hV ht, hI, mul_le_mul_of_nonneg_left hm hd]

private lemma sqrt_four {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (a*b*c*d) = (Real.sqrt a*Real.sqrt b)*(Real.sqrt c*Real.sqrt d) := by
  rw [Real.sqrt_mul (mul_nonneg (mul_nonneg ha hb) hc), Real.sqrt_mul (mul_nonneg ha hb), Real.sqrt_mul ha, mul_assoc]

/-- Splitting red and blue into independent lists of components does not
increase their total capacity.  This form allows extra labels in a child and
arbitrary reductions of the four child populations. -/
theorem component_capacity {R B : Type*} (reds : Finset R) (blues : Finset B)
    (r₁ r₂ : R → ℝ) (b₁ b₂ : B → ℝ)
    (hr₁ : ∀ i, 0 ≤ r₁ i) (hr₂ : ∀ i, 0 ≤ r₂ i) (hb₁ : ∀ i, 0 ≤ b₁ i) (hb₂ : ∀ i, 0 ≤ b₂ i) :
    ∑ r ∈ reds, ∑ b ∈ blues, Real.sqrt (r₁ r * r₂ r * b₁ b * b₂ b) ≤
      Real.sqrt ((∑ r ∈ reds, r₁ r) * (∑ r ∈ reds, r₂ r) * (∑ b ∈ blues, b₁ b) * (∑ b ∈ blues, b₂ b)) := by
  have hrow := Real.sum_sqrt_mul_sqrt_le reds hr₁ hr₂
  have hcol := Real.sum_sqrt_mul_sqrt_le blues hb₁ hb₂
  have nn : 0 ≤ ∑ b ∈ blues, Real.sqrt (b₁ b) * Real.sqrt (b₂ b) := by positivity
  have hnew := mul_le_mul hrow hcol nn (by positivity)
  rw [sqrt_four (Finset.sum_nonneg (fun i _ => hr₁ i)) (Finset.sum_nonneg (fun i _ => hr₂ i)) (Finset.sum_nonneg (fun i _ => hb₁ i))]
  refine le_trans (le_of_eq ?_) hnew
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  exact sqrt_four (hr₁ r) (hr₂ r) (hb₁ b)

end
end Erdos101.Prune1
