import Submission.E713.FanLocal

/-! # Localized arc budget

Sums here count **oriented** edges. `budget_bound` retains the saving on
edges entirely outside the marked set. The `1/L` error pays for a single
ordinary vertex used as a rich alternative at both ends of an edge.
-/
namespace E713.Fan
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable def arcs {M : Type*} [AddCommMonoid M] (f : V → V → M) : M := ∑ x, ∑ a ∈ N G x, f x a
noncomputable abbrev volume := ∑ x, G.degree x

theorem arcs_swap {M : Type*} [AddCommMonoid M] (f : V → V → M) : arcs G (fun x a => f a x) = arcs G f :=
  sum_comm' (fun x y => by simp [adj_comm])

theorem arcs_mono {M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M] {f g : V → V → M}
    (h : ∀ x a, G.Adj x a → f x a ≤ g x a) : arcs G f ≤ arcs G g :=
  sum_le_sum fun x _ => sum_le_sum fun a ha => h x a ((G.mem_neighborFinset _ _).mp ha)

@[simp] theorem arcs_const (k : ℕ) : arcs G (fun _ _ => k) = k * volume G := by
  simp [arcs,volume, mul_comm k, sum_mul]

theorem labels_sum (S : V → V → Finset V) : arcs G (fun x a => (S x a).card) =
    ∑ y, ∑ x, ((N G x).filter fun a => y ∈ S x a).card := by
  have h (x a : V) : (S x a).card = ∑ y, if y ∈ S x a then 1 else 0 := by rw [sum_boole]; simp
  simp only [arcs,h,card_filter]
  conv_lhs => enter [2,x]; rw [sum_comm]
  rw [sum_comm]

noncomputable def charges (A : Finset V) (L : ℕ) (x a : V) := if x ∈ A then rich G L x a else ∅
noncomputable def slots (A : Finset V) (L : ℕ) (x a : V) := insert x (charges G A L x a)
noncomputable abbrev T (A : Finset V) (L : ℕ) (x a : V) := (slots G A L x a).card
noncomputable def outsideArcs (A : Finset V) := arcs G fun x a => if x ∉ A ∧ a ∉ A then 1 else (0:ℕ)

@[simp] theorem mem_charges {A : Finset V} {L : ℕ} {x a y : V} : y ∈ charges G A L x a ↔
    x ∈ A ∧ G.Adj a y ∧ y ≠ x ∧ L ≤ w G x y := by
  by_cases h : x ∈ A <;> simp [charges,h]

theorem T_eq (A : Finset V) (L : ℕ) (x a : V) : T G A L x a = 1+(charges G A L x a).card := by
  simp [T,slots,card_insert_of_notMem,add_comm]

theorem T_pos (A : Finset V) (L : ℕ) (x a : V) : 0 < T G A L x a := by rw [T_eq]; omega

theorem rich_le {A : Finset V} {L : ℕ} (hf : FreeOn G A 9) (hl : 20 ≤ L) {x a : V}
    (act : x ∈ A ∨ a ∈ A) (e : G.Adj x a) : (rich G L x a).card ≤ 8 :=
  (card_le_card subset_union_left).trans (Nat.le_of_lt_succ (rich_union_lt G hl e (hf act)))

theorem charges_le {A : Finset V} {L : ℕ} (hf : FreeOn G A 9) (hl : 20 ≤ L) {x a : V} (e : G.Adj x a) :
    (charges G A L x a).card ≤ 8 := by
  by_cases hx : x ∈ A
  · simpa only [charges,if_pos hx] using rich_le G hf hl (Or.inl hx) e
  · simp [charges,hx]

theorem T_le {A : Finset V} {L : ℕ} (hf : FreeOn G A 9) (hl : 20 ≤ L) {x a : V} (e : G.Adj x a) :
    T G A L x a ≤ 9 := by rw [T_eq]; have := charges_le G hf hl e; omega

private noncomputable def U (A : Finset V) (L : ℕ) (y : V) := A.filter fun x => G.Adj x y ∧ L ≤ w G x y

private theorem heavy_mass (A : Finset V) (L : ℕ) : L * ∑ y, (U G A L y).card ≤ arcs G (fun x a => (charges G A L x a).card) := by
  rw [labels_sum,mul_sum]; apply sum_le_sum; intro y _
  rw [show (U G A L y).card = ((univ : Finset V).filter fun x => x ∈ U G A L y).card by simp,card_filter,mul_sum]
  apply sum_le_sum; intro x _; by_cases hx : x ∈ U G A L y
  · obtain ⟨hA,hxy,hL⟩ := mem_filter.mp hx
    have eq : ((N G x).filter fun a => y ∈ charges G A L x a) = common G x y := by
      ext a; simp [hA,hxy.ne.symm,hL,adj_comm]
    simpa only [if_pos hx,mul_one,eq] using hL
  · simp [hx]

private theorem dup_mass {A : Finset V} {L : ℕ} (hf : FreeOn G A 9) (hl : 20 ≤ L) :
    arcs G (fun x a => (charges G A L x a ∩ charges G A L a x).card) ≤ 8 * ∑ y, (U G A L y).card := by
  rw [labels_sum,mul_sum]; apply sum_le_sum; intro y _
  rw [show (U G A L y).card = ((univ : Finset V).filter fun x => x ∈ U G A L y).card by simp,card_filter,mul_sum]
  apply sum_le_sum; intro x _
  let Z := (N G x).filter fun a => y ∈ charges G A L x a ∩ charges G A L a x
  have prop {a} (ha : a ∈ Z) : x ∈ U G A L y ∧ a ∈ rich G L y x := by
    obtain ⟨e,hy⟩ := mem_filter.mp ha
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hy
    obtain ⟨hx,_,_,hl₁⟩ := (mem_charges G).mp h₁
    obtain ⟨_,hxy,hya,hl₂⟩ := (mem_charges G).mp h₂
    exact ⟨mem_filter.mpr ⟨hx,hxy,hl₁⟩,mem_rich.mpr ⟨(G.mem_neighborFinset _ _).mp e,hya.symm, by rw [w,common_comm G y a]; exact hl₂⟩⟩
  by_cases hx : x ∈ U G A L y
  · obtain ⟨hA,hxy,_⟩ := mem_filter.mp hx
    exact (card_le_card fun _ h => (prop h).2).trans (by simpa only [if_pos hx,mul_one] using rich_le G hf hl (Or.inr hA) hxy.symm)
  · have he : Z = ∅ := eq_empty_iff_forall_notMem.mpr (fun _ h => hx (prop h).1)
    change Z.card ≤ _; simp [he]

/-- Oriented inequality with no rounding or asymptotic notation. -/
theorem budget_bound {A : Finset V} {L : ℕ} (hf : FreeOn G A 9) (hl : 20 ≤ L) :
    L * (arcs G (T G A L) + 4 * outsideArcs G A) ≤ (5*L+32) * volume G := by
  let S := charges G A L
  let dup (x a : V) := (S x a ∩ S a x).card
  let out (x a : V) : ℕ := if x ∉ A ∧ a ∉ A then 1 else 0
  have loc (x a) (e : G.Adj x a) : T G A L x a + T G A L a x + 8*out x a ≤ 10 + dup x a := by
    by_cases h : x ∈ A ∨ a ∈ A
    · have sub : S x a ∪ S a x ⊆ rich G L x a ∪ rich G L a x := by
        intro y hy; rcases mem_union.mp hy with h|h
        · exact mem_union_left _ (mem_rich.mpr ((mem_charges G).mp h).2)
        · exact mem_union_right _ (mem_rich.mpr ((mem_charges G).mp h).2)
      have bound := (card_le_card sub).trans_lt (rich_union_lt G hl e (hf h))
      have iden := card_union_add_card_inter (S x a) (S a x)
      have neg : ¬ (x ∉ A ∧ a ∉ A) := fun hn => h.elim hn.1 hn.2
      simp only [T_eq,out,if_neg neg,mul_zero,add_zero,dup]; dsimp only [S] at *; omega
    · push Not at h; simp [out,T_eq,charges,h.1,h.2,dup,S]
  have p := arcs_mono G loc
  have swap := arcs_swap G (T G A L)
  have c10 := arcs_const G 10
  have ps : 2 * (arcs G (T G A L) + 4*outsideArcs G A) ≤ 10*volume G + arcs G dup := by
    simp only [arcs,sum_add_distrib,← mul_sum] at p c10 swap
    change 2*((∑ x, ∑ a ∈ N G x, T G A L x a)+4*(∑ x, ∑ a ∈ N G x, out x a)) ≤ _
    simp only [arcs]; omega
  have hc := arcs_mono G fun x a e => charges_le G hf hl e
  rw [arcs_const] at hc
  have hd : L * arcs G dup ≤ 64 * volume G := calc
    _ ≤ L * (8 * ∑ y, (U G A L y).card) := Nat.mul_le_mul_left _ (dup_mass G hf hl)
    _ = 8 * (L * ∑ y, (U G A L y).card) := by ring
    _ ≤ 8 * (8 * volume G) := Nat.mul_le_mul_left _ ((heavy_mass G A L).trans hc)
    _ = _ := by ring
  have hn := Nat.mul_le_mul_left L ps
  nlinarith only [hn,hd]

end E713.Fan
