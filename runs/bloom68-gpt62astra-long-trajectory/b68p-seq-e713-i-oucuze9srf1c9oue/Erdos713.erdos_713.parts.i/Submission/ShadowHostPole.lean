import Submission.ShadowHostBudget

/-! Pair-pool saturation and the local bad relation. All exceptions here are
unweighted ordered point pairs, including tests transferred from ambient labels. -/
namespace Shadow713.Host
open Finset SimpleGraph Function
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V : Type} [Fintype V] {G : SimpleGraph V} {k e : ℝ} {d : ℕ}

def raw (G : SimpleGraph V) (p : V) := trace G p (fun _ _ ↦ False)

def poleTrace (G : SimpleGraph V) (p : V) (R : Finset (V × V)) (k t : ℝ) := trace G p fun x y ↦
  spoke G p x = spoke G p y ∨ (x.val,y.val) ∈ R ∨ ((raw G p).mult {x,y} : ℝ) < (1-t)*k

theorem block_univ_sum (p : V) (bad : Point G p → Point G p → Prop) :
    ∑ b, (((trace G p bad).block b).card : ℝ) = ∑ b, ((blockV G p b).card : ℝ) := by simp_rw [block_card]

theorem mass_cap {p : V} (B : Budget G k e d) :
    ∑ b, ((blockV G p b).card : ℝ) ≤ Fintype.card (Point G p)*(d:ℝ)^2 := by
  rw [← block_univ_sum p (fun _ _ ↦ False)]
  suffices hh : ∑ b, ((raw G p).block b).card ≤ Fintype.card (Point G p)*d^2 by exact_mod_cast hh
  rw [sum_fibres]; refine (sum_le_sum ?_).trans_eq (by simp : ∑ _x : Point G p, d^2 = _)
  intro x _; refine (card_le_card ?_).trans (point_cap B.cap x.val)
  intro b h; simp only [mem_filter] at h; exact mem_safeSet.mpr (safe_swap (mem_block.mp h.2).2)

theorem Budget.dsq (B : Budget G k e d) : (d:ℝ)^2 ≤ (1+3*e)*k^2 := by
  have hh := sq_le_sq' (show -((1+e)*k) ≤ (d:ℝ) by have := B.small; have := B.one; linarith [mul_nonneg B.small.le (show 0 ≤ k by linarith only [B.one]), Nat.cast_nonneg (α := ℝ) d]) B.sharp
  rw [mul_pow] at hh; refine hh.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  nlinarith [mul_nonneg B.small.le (sub_nonneg.mpr B.small_le)]

theorem Budget.size (B : Budget G k e d) (p : V) :
    (Fintype.card (Point G p) : ℝ) ≤ (1+3*e)*k^2 := by
  rw [card_point]; exact (by exact_mod_cast point_cap B.cap p : ((safeSet G p).card : ℝ) ≤ (d:ℝ)^2) |>.trans B.dsq

theorem point_lower {p : V} (B : Budget G k e d) {s : ℝ} (hm : (1-s)*k^4 ≤ ∑ b, ((blockV G p b).card : ℝ)) :
    (1-s-12*e)*k^2 ≤ Fintype.card (Point G p) := by
  have kp : 0 < k := by linarith only [B.one]
  have h₁ := (hm.trans (mass_cap B)).trans (mul_le_mul_of_nonneg_left B.dsq (Nat.cast_nonneg _))
  have h₂ : (Fintype.card (Point G p) : ℝ) ≤ 4*k^2 := (B.size p).trans (mul_le_mul_of_nonneg_right (by linarith only [B.small_le]) (sq_nonneg _))
  apply le_of_mul_le_mul_right (a := k^2) _ (pow_pos kp _)
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 3*e*k^2 by have := B.small; positivity)]

variable {p : V}
private abbrev Off (G : SimpleGraph V) (p : V) := (univ : Finset (Point G p)).offDiag

def low (G : SimpleGraph V) (p : V) (k t : ℝ) := (Off G p).filter fun q ↦ ((raw G p).mult {q.1,q.2} : ℝ) < (1-t)*k

private theorem load_sum (p : V) : ∑ q ∈ Off G p, (raw G p).mult {q.1,q.2} =
    ∑ b, (((raw G p).block b).offDiag.card) := by
  let T := raw G p
  have tr := transpose (Off G p) (univ : Finset V) (fun q b ↦ q.1 ∈ T.block b ∧ q.2 ∈ T.block b)
  refine Eq.trans ?_ (tr.trans ?_) <;> apply sum_congr rfl
  · intro q _; unfold Trace.mult; congr 1; ext b; simp [T,mem_pairPool]
  · intro b _; congr 1; ext q; simp [T,Off,and_left_comm,and_assoc,and_comm]

private theorem off_lower (s : Finset (Point G p)) : (s.card:ℝ)^2 - s.card ≤ s.offDiag.card := by
  rw [offDiag_card,sq]; apply sub_le_iff_le_add.mpr; exact_mod_cast (show s.card*s.card ≤ (s.card*s.card-s.card)+s.card by omega)

theorem low_cost (sqf : SquareFree G) (B : Budget G k e d) {s t : ℝ}
    (hm : (1-s)*k^4 ≤ ∑ b, ((blockV G p b).card : ℝ)) :
    ((low G p k t).card : ℝ)*(t*k) ≤ (31*e+2*s)*k^5 + 2*k^4 := by
  let T := raw G p
  let L := (1+e)*k
  let N : ℝ := Fintype.card (Point G p)
  have kp : 0 < k := by linarith only [B.one]
  have ep := B.small
  have hu (q : Point G p × Point G p) (hq : q ∈ Off G p) : (T.mult {q.1,q.2} : ℝ) ≤ L :=
    (Nat.cast_le.mpr ((pair_cap sqf (mem_offDiag.mp hq).2.2).trans (B.cap _))).trans B.sharp
  have hcharge : ((low G p k t).card:ℝ)*(t*k) ≤ ∑ q ∈ Off G p, (L - T.mult {q.1,q.2}) := by
    calc _ = ∑ _q ∈ low G p k t, t*k := by simp
         _ ≤ ∑ q ∈ low G p k t, (L - T.mult {q.1,q.2}) := by
           apply sum_le_sum; intro q hq; have hh := (mem_filter.mp hq).2
           change ((T.mult {q.1,q.2} : ℝ) < (1-t)*k) at hh
           dsimp only [L]; linarith only [hh,mul_nonneg ep.le kp.le]
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun q hq _ ↦ sub_nonneg.mpr (hu q hq))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hcharge
  have hx : ((Off G p).card:ℝ) ≤ N^2 := by
    dsimp only [N,Off]; rw [offDiag_card,card_univ,sq]; exact_mod_cast (Nat.sub_le .. : _ - _ ≤ _*_) 
  have budget : N^2*L ≤ (1+31*e)*k^5 := by
    have hs : N ≤ (1+3*e)*k^2 := B.size p
    calc _ ≤ ((1+3*e)*k^2)^2 * L := by gcongr
         _ = ((1+3*e)^2*(1+e))*k^5 := by dsimp only [L]; ring
         _ ≤ _ := by
           apply mul_le_mul_of_nonneg_right _ (pow_nonneg kp.le _)
           have e₂ := mul_le_mul_of_nonneg_left B.small_le ep.le
           have e₃ := mul_le_mul_of_nonneg_left e₂ ep.le
           nlinarith only [e₂,e₃]
  let f (b : V) : ℝ := (T.block b).card
  have hsum : ∑ q ∈ Off G p, (T.mult {q.1,q.2} : ℝ) = ∑ b, (((T.block b).offDiag.card) : ℝ) := by exact_mod_cast load_sum (G := G) p
  have hlow := sum_le_sum (s := univ) (fun b _ ↦ off_lower (T.block b))
  rw [sum_sub_distrib] at hlow
  have hmass : (1-s)*k^4 ≤ ∑ b, f b := by simpa only [f,T,raw,block_card] using hm
  have hup : ∑ b, f b ≤ 2*k^4 := by
    have hh := sum_le_sum (s := univ) (fun b _ ↦ (Nat.cast_le.mpr ((block_cap (bad := fun _ _ ↦ False) sqf b).trans (B.cap p))).trans B.two)
    simpa only [f,T,raw,sum_const,card_univ,nsmul_eq_mul,B.order,show k^3*(2*k)=2*k^4 by ring] using hh
  have htan := tangent f k; rw [B.order] at htan
  have hcap := (mul_le_mul_of_nonneg_right hx (show 0 ≤ L by dsimp [L]; positivity)).trans budget
  rw [hsum] at hcharge
  change (∑ b, (f b)^2) - (∑ b, f b) ≤ _ at hlow
  linarith only [hcharge,hcap,htan,hlow,hup,mul_le_mul_of_nonneg_left hmass (show 0 ≤ 2*k by positivity)]

/-- All collisions on one radial cost only `|X| d` per pole; only the
*different*-radial part of the ambient test is charged to its global mass. -/
theorem bad_count (R : Finset (V × V)) (k t : ℝ) {d : ℕ} (hd : ∀ v, deg G v ≤ d) :
    (poleTrace G p R k t).badPairs.card ≤ Fintype.card (Point G p)*d +
      (R.filter fun q ↦ q ∈ jets G p).card + (low G p k t).card := by
  let Q := (poleTrace G p R k t).badPairs
  let eq (q : Point G p × Point G p) := spoke G p q.1 = spoke G p q.2
  let E := Q.filter eq
  have he : E.card ≤ Fintype.card (Point G p)*d := by
    refine (Marked.by_fibres E univ Prod.fst d (fun _ _ ↦ mem_univ _) ?_).trans_eq (by simp)
    intro x _; apply le_trans _ (hd (spoke G p x))
    apply card_le_card_of_injOn (t := Support.nb G (spoke G p x)) (fun q ↦ q.2.val)
    · intro q h; simp only [mem_coe,mem_filter] at h; obtain ⟨hq,hx⟩ := h; have hxy := (mem_filter.mp hq).2
      change spoke G p q.1.val = spoke G p q.2.val at hxy; rw [← hx,hxy]; exact Support.mem_nb.mpr (spoke_edges q.2.property).2.symm
    · intro a ha b hb hh; simp only [mem_coe,mem_filter] at ha hb; exact Prod.ext (ha.2.trans hb.2.symm) (Subtype.ext hh)
  let val (q : Point G p × Point G p) := (q.1.val,q.2.val)
  let F := Q.filter fun q ↦ ¬eq q ∧ val q ∈ R
  have hf : F.card ≤ (R.filter fun q ↦ q ∈ jets G p).card := by
    apply card_le_card_of_injOn val
    · intro q h; have ⟨hn,hr⟩ := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨hr,mem_filter.mpr ⟨mem_product.mpr ⟨mem_safeSet.mpr q.1.property,mem_safeSet.mpr q.2.property⟩,hn⟩⟩
    · intro a _ b _ h; exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have sub : Q ⊆ E ∪ F ∪ low G p k t := by
    intro q h; have hq := h; simp only [Q,Trace.badPairs,mem_filter,mem_univ,true_and] at hq; obtain ⟨hd,hb⟩ := hq
    by_cases hr : eq q; · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,hr⟩))
    rcases hb with hr'|hR|hl
    · exact (hr hr').elim
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,hr,hR⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hd⟩,hl⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add he hf)) _))

end
end Shadow713.Host
