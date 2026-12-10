import Submission.E101.Additive.SamplerSix

/-! # Conditional last counting step on private readouts

The cap is on a single *redraw*, not on the physical parallel banks. This
is the progression-count proof of the capped vector bound (`SmallDifference`,
`notes/FiniteGauge.lean`) directly in a real module; it does not import Spec.
-/
noncomputable section
open Finset
open scoped Classical Pointwise
namespace E101.Terminal.Sampler

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- At most four read vectors on an affine line of nonzero direction. -/
def LineCap (A : Finset V) : Prop := ∀ x g : V, g ≠ 0 → (A.filter (fun a => ∃ i : ℝ, a=x+i • g)).card ≤ 4

/-- The one-law bound needs a cap only on the first of the three vector lists. -/
theorem capped_sums (k : ℕ) (hk : 0 < k) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ A B C : Finset V,
    A.card ≤ n → B.card ≤ n → C.card ≤ n → LineCap A →
    k*((A ×ˢ B).filter (fun p => p.1+p.2 ∈ C)).card < n*n := by
  let K := 16384*k^6
  let L := 4*K^5+1
  refine ⟨4*k*colors K 1 L+1,?_⟩
  intro n hn A B C aN bN cN cap
  by_contra! dense
  obtain ⟨U,sub,size,diff⟩ := Erdos101Research.dense_graph_bsg_explicit k hk A B C n ((Nat.succ_pos _).trans_le hn) aN bN cN dense
  have many : colors K 1 L < U.card := by
    by_contra! h; have := size.trans (Nat.mul_le_mul_left _ h); omega
  have hU := card_pos.mp (Nat.zero_le _ |>.trans_lt many)
  obtain ⟨g,hg,steps⟩ := scalar_collision (t := 1) one_ne_zero hU diff (by simpa using diff) 1 L many
  let S := U+((U-U)-(U-U))
  have sc : S.card ≤ K^5*U.card := by
    have e : S = (3 : ℕ) • U - (2 : ℕ) • U := by
      dsimp [S]; simp only [show (3 : ℕ) • U = 2 • U + U from succ_nsmul U 2,two_nsmul,sub_eq_add_neg,neg_add_rev,neg_neg]; ac_rfl
    rw [e]; exact growth hU diff 3 2
  let Y : Finset (V × Fin L) := U ×ˢ univ
  let f (p : V × Fin L) := p.1+(p.2.val : ℝ) • g
  have into (p) (hp : p ∈ Y) : f p ∈ S := by
    apply add_mem_add (mem_product.mp hp).1
    simpa only [Fin.val_zero,pow_zero,one_smul,Nat.cast_smul_eq_nsmul] using steps 0 p.2
  have bound : Y.card ≤ 4*S.card := by
    apply card_le_mul_card_image_of_maps_to into
    intro y _; refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_) (cap y g hg)
    · intro p hp; obtain ⟨hp,eqn⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub (mem_product.mp hp).1, -(p.2.val : ℝ),by rw [←eqn,neg_smul]; dsimp [f]; abel⟩
    · rintro ⟨a,i⟩ hi ⟨a',j⟩ hj ea
      obtain rfl : a = a' := ea
      have eqn := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      have ij := smul_left_injective ℝ hg (add_left_cancel eqn)
      exact Prod.ext rfl (Fin.ext (Nat.cast_injective ij))
  have contra : U.card*L ≤ U.card*(4*K^5) := calc
    _ = Y.card := by simp [Y]
    _ ≤ _ := bound
    _ ≤ 4*(K^5*U.card) := Nat.mul_le_mul_left _ sc
    _ = _ := by ring
  exact (Nat.not_succ_le_self _) (Nat.le_of_mul_le_mul_left contra hU.card_pos)

/-- Once private packet readouts give actual sums on the designated pairs,
their cap contradicts sampling. Injectivity and the cap are required only
on used inputs, and no growth assumption is imposed on their vector values.
`C` bounds the scalar output levels in the already sampled coefficient box. -/
theorem private_sum_obstruction (M C : ℕ) (hM : 0 < M) (hC : 0 < C) : ∃ N₀ : ℕ,
    ∀ (B : Finset ℝ) (E : Finset (ℝ × ℝ)), N₀ ≤ B.card → E ⊆ B ×ˢ B → B.card^2 ≤ M*E.card →
    (B+B).card ≤ C*B.card → ∀ (a b c : ℝ → V),
    (E.image Prod.fst : Set ℝ).InjOn a → (E.image Prod.snd : Set ℝ).InjOn b →
    LineCap ((E.image Prod.fst).image a) → (∀ w ∈ E, a w.1+b w.2=c (w.1+w.2)) → False := by
  let k := C^2*M
  obtain ⟨n₀,th⟩ := capped_sums (V := V) k (by dsimp [k]; positivity)
  refine ⟨n₀,?_⟩
  intro B E large sub mass plus a b c ia ib cap law
  let A₁ := (E.image Prod.fst).image a
  let B₁ := (E.image Prod.snd).image b
  let C₁ := (B+B).image c
  have pn : B.card ≤ C*B.card := Nat.le_mul_of_pos_left _ hC
  have small := th (C*B.card) (large.trans pn) A₁ B₁ C₁
    (card_image_le.trans ((card_le_card (image_subset_iff.mpr (fun _ h => (mem_product.mp (sub h)).1))).trans pn))
    (card_image_le.trans ((card_le_card (image_subset_iff.mpr (fun _ h => (mem_product.mp (sub h)).2))).trans pn))
    (card_image_le.trans plus) cap
  have keep : E.card ≤ ((A₁ ×ˢ B₁).filter fun w => w.1+w.2 ∈ C₁).card := by
    apply card_le_card_of_injOn (Prod.map a b)
    · intro w hw; obtain ⟨hl,hr⟩ := mem_product.mp (sub hw)
      exact mem_filter.mpr ⟨mk_mem_product (mem_image_of_mem a (mem_image_of_mem Prod.fst hw))
        (mem_image_of_mem b (mem_image_of_mem Prod.snd hw)),(law w hw).symm ▸ mem_image_of_mem c (add_mem_add hl hr)⟩
    · intro p hp q hq e; exact Prod.ext (ia (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) (congrArg Prod.fst e))
        (ib (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) (congrArg Prod.snd e))
  apply small.not_ge
  calc _ = C^2*B.card^2 := by ring
       _ ≤ C^2*(M*E.card) := Nat.mul_le_mul_left _ mass
       _ = k*E.card := by dsimp [k]; ring
       _ ≤ _ := Nat.mul_le_mul_left _ keep

/-- No further small-sumset assumption even on the coefficient indices:
`Q(t)` gives the sum-level bound. Apply after `terminal_six` has chosen `M`
and take the maximum of its side threshold and this one. The remaining
premise is geometric: private, injective and jointly additive capped
readouts on the designated pairs of this *one* family. -/
theorem no_private_readouts {t : ℝ} (alg : IsIntegral ℚ t) {M : ℕ} (hM : 0 < M) :
    ∃ L₁ : ℕ, 0 < L₁ ∧ ∀ L ≥ L₁, let B := powerBox t (minpoly ℚ t).natDegree L
    ∀ {r q : ℕ} {E u v P} (F : Family (r := r+1) (q := q) B E u v P M) (i j : Fin (r+1)),
    let pairs := F.starts.image fun s => (s (i.castAdd (r+1)),s (Fin.natAdd (r+1) j))
    ∀ (a b c : ℝ → V), (pairs.image Prod.fst : Set ℝ).InjOn a → (pairs.image Prod.snd : Set ℝ).InjOn b →
      LineCap ((pairs.image Prod.fst).image a) → (∀ w ∈ pairs, a w.1+b w.2=c (w.1+w.2)) → False := by
  let u : Fin 0 → Fin 0 → ℝ := Fin.elim0
  obtain ⟨C,hC,lists⟩ := walk_geometry alg u u (fun i => i.elim0) (fun i => i.elim0)
  obtain ⟨N₀,finish⟩ := private_sum_obstruction (V := V) M C hM hC
  refine ⟨N₀+1,Nat.succ_pos _,?_⟩
  intro L hL B r q E u' v P F i j pairs
  have hB : L ≤ B.card := by rw [powerBox_card]; exact Nat.le_self_pow (minpoly.natDegree_pos alg).ne' _
  apply finish B pairs ((Nat.le_succ N₀).trans (hL.trans hB)) _ (F.designated_pairs ((Nat.succ_pos _).trans_le (hL.trans hB)) i j)
    (lists L ((Nat.succ_pos _).trans_le hL)).plus
  intro p hp; obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
  exact mk_mem_product (mem_cube.mp (F.start_mem hs) _) (mem_cube.mp (F.start_mem hs) _)

end E101.Terminal.Sampler
