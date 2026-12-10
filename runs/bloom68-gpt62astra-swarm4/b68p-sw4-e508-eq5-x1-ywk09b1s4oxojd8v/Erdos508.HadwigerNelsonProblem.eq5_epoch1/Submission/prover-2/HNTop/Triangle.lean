import Submission.HNTop.TrianglePin
import Submission.HNTop.TriangleClean

/-! # No triangle in a clean double link

The only additional input beyond the hypotheses of `exists_cyclic_planeLink` is
that no ambient palette contains all five labels. This is used at four
rotated endpoints to obtain two pins with the same missing clique label.
-/
namespace HNTop.Triangle
open Set Filter
open scoped Topology

private theorem pair_cases : ∀ m k : Fin 3, k = m ∨ k = m+1 ∨ k = m+2 := by decide
private theorem pair_distinct : ∀ m : Fin 3, m ≠ m+1 ∧ m ≠ m+2 := by decide

/-- `A` lists the three clique labels and `J` the two remaining labels. -/
def Names (A : Fin 3 → Fin 5) (J : Bool → Fin 5) := ∀ k, k ∈ range A ∨ k ∈ range J

private theorem cap_of_missing {A : Fin 3 → Fin 5} {J : Bool → Fin 5} (N : Names A J)
    {P : Set (Fin 5)} {m : Fin 3} (hm : A m ∉ P) (hJ : ∀ j, J j ∉ P) : P ⊆ {A (m+1), A (m+2)} := by
  intro k hk
  rcases N k with ⟨r,rfl⟩|⟨r,rfl⟩
  · rcases pair_cases m r with rfl|rfl|rfl
    · exact (hm hk).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact (hJ r hk).elim

private theorem no_triple_germ {O : Fin 5 → Set ℂ} (ho : ∀ i, IsOpen (O i))
    (hd : Dense (⋃ i, O i)) (hp : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1)
    {A : Fin 3 → Fin 5} (inj : Function.Injective A) (z : ℂ) (t : ℝ) :
    ¬ (∀ᶠ s in 𝓝 t, ∀ k, A k ∈ pal O (z+dir s)) := by
  intro h
  obtain ⟨l,r,hl,hsub⟩ := h.exists_Ioo_subset
  let K := (fun s : ℝ ↦ z+dir s) '' Ioo l r
  have hK : K ⊆ closure (O (A 0)) ∩ closure (O (A 1)) ∩ closure (O (A 2)) :=
    image_subset_iff.mpr (fun _ h ↦ ⟨⟨hsub h 0, hsub h 1⟩,hsub h 2⟩)
  have hc : IsPreconnected K := isPreconnected_Ioo.image _ (by fun_prop)
  have htd := isTotallyDisconnected_triple_closure O ho hd hp (a := A 0) (b := A 1) (c := A 2)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  obtain ⟨s,hts,hs⟩ := exists_between (lt_min hl.2 (show t<t+Real.pi by linarith [Real.pi_pos]))
  have e := htd K hK hc (mem_image_of_mem _ hl) (mem_image_of_mem _ ⟨hl.1.trans hts, (lt_min_iff.mp hs).1⟩)
  have he := add_left_cancel e
  have he' : Circle.exp t = Circle.exp s := Subtype.ext he
  exact hts.ne (Circle.exp_injOn_Icc (a := t) (b := t+Real.pi) (by linarith [Real.pi_pos])
    ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hts.le,(lt_min_iff.mp hs).2.le⟩ he')

/-- All directions, including exceptional switch directions, carry a complementary
label on the root ring. The triple-locus obstruction suffices on a single open arc. -/
theorem root_ring_hits {O : Fin 5 → Set ℂ} (ho : ∀ i, IsOpen (O i)) (hd : Dense (⋃ i, O i))
    (hp : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1) {z : ℂ}
    {A : Fin 3 → Fin 5} {J : Bool → Fin 5} (N : Names A J) (inj : Function.Injective A)
    (hc : ∀ m : Fin 3, (planeLink O z).Adj (A (m+1)) (A (m+2))) (t : ℝ) :
    ∃ j, J j ∈ pal O (z+dir t) := by
  by_contra! h
  apply no_triple_germ ho hd hp inj z t
  have hcont : Continuous (fun s : ℝ ↦ z+dir s) := by fun_prop
  filter_upwards [(hcont.tendsto t).eventually (near_pal O _)] with s hs
  intro m; by_contra hm
  exact link_excludes ho hd hp (hc m) (by simp [dist_self_add_right] : dist z (z+dir s)=1)
    (cap_of_missing N hm fun j hj ↦ h j (hs hj))

/-- Realize the abstract binary trace with the two *ambient* complementary supports. -/
def ringTrace {O : Fin 5 → Set ℂ} (ho : ∀ i, IsOpen (O i))
    (hp : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1) (z : ℂ) (J : Bool → Fin 5)
    (hits : ∀ t, ∃ j, J j ∈ pal O (z+dir t)) : Trace step where
  T i := {t | z+dir t ∈ closure (O (J i))}
  closed _ := isClosed_closure.preimage (continuous_const.add dir_cont)
  covers i t hm := by
    obtain ⟨j,hj⟩ := hits t
    cases i <;> cases j <;> first | exact hj | exact (hm hj).elim
  forward i t hg := by
    have he := hex_sum (t+step)
    rw [add_sub_cancel_right, show t+step+step=t+2*step by ring, add_comm] at he
    simpa only [Set.mem_ofPred_eq, add_assoc, he] using arc_sum_exclusion (ho (J i)) (hp (J i)) hg (cross_plus t)
  backward i t hg := by
    have he := hex_sum (t-step)
    rw [sub_add_cancel, show t-step-step=t-2*step by ring] at he
    simpa only [Set.mem_ofPred_eq, add_assoc, he] using arc_sum_exclusion (ho (J i)) (hp (J i)) hg (cross_minus t)

/-- At a gap endpoint with `A m` absent, all sufficiently near clean centers in
the other two clique labels are at distance exactly one from this endpoint. -/
theorem pin_clean_of_missing {O : Fin 5 → Set ℂ} (ho : ∀ i, IsOpen (O i))
    (hd : Dense (⋃ i, O i)) (hp : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1)
    {A : Fin 3 → Fin 5} {J : Bool → Fin 5} (N : Names A J) {z : ℂ}
    {hits : ∀ t, ∃ j, J j ∈ pal O (z+dir t)} {s : ℝ} {i : Bool}
    (G : (ringTrace ho hp z J hits).Gap s i) {m : Fin 3} (hmiss : A m ∉ pal O (z+dir s)) :
    ∀ᶠ x in 𝓝 z, planePair O (A (m+1)) (A (m+2)) x → dist x (z+dir s) = 1 := by
  let B := ringTrace ho hp z J hits
  let w (uv : ℝ × ℝ) := z+dir uv.1+dir uv.2
  let pq := (s+step,s-step)
  have hw : w pq = z+dir s := by dsimp [w,pq]; rw [add_assoc,hex_sum]
  have hcont : Continuous w := by dsimp [w]; fun_prop
  have hnear : ∀ᶠ uv in 𝓝 pq, A m ∉ pal O (w uv) := by
    have ht : Tendsto w (𝓝 pq) (𝓝 (z+dir s)) := hw ▸ hcont.tendsto pq
    filter_upwards [ht.eventually (near_pal O _)] with x hx hx' using hmiss (hx hx')
  have hsin : Real.sin (pq.1-pq.2) ≠ 0 := by
    dsimp [pq]; rw [show s+step-(s-step)=2*step by ring]
    apply (Real.sin_pos_of_pos_of_lt_pi _ _).ne' <;> dsimp [step] <;> linarith [Real.pi_pos]
  have hT : Continuous (fun uv : ℝ × ℝ ↦ Real.sin (uv.1-uv.2)) := by fun_prop
  have hbox : ∀ᶠ uv in 𝓝 pq, ∀ j, uv.1 ∈ B.pure j → uv.2 ∈ B.pure (!j) →
      pal O (w uv) ⊆ {A (m+1), A (m+2)} := by
    filter_upwards [hnear, (hT.tendsto pq).eventually_ne hsin] with uv hm hs
    intro j hu hv
    have hc := arc_sum_exclusion (ho (J j)) (hp (J j)) (B.pure_germ hu) hs
    have hs' : Real.sin (uv.2-uv.1) ≠ 0 := by rw [← neg_sub, Real.sin_neg, neg_ne_zero]; exact hs
    have hc' := arc_sum_exclusion (ho (J (!j))) (hp (J (!j))) (B.pure_germ hv) hs'
    apply cap_of_missing N hm
    intro k
    rcases (show k=j ∨ k=(!j) by cases j <;> cases k <;> decide) with rfl|rfl
    · exact hc
    · change z+dir uv.1+dir uv.2 ∉ closure (O (J (!j)))
      rw [add_right_comm]; exact hc'
  filter_upwards [gap_pin B G z (fun y ↦ pal O y ⊆ {A (m+1),A (m+2)}) hbox] with x hx
  exact fun hc ↦ hx (fun w hw he ↦ clean_excludes ho hd hp hc he hw)

private theorem label_left {O : Fin 5 → Set ℂ} {z : ℂ} {a b : Fin 5}
    (h : (planeLink O z).Adj a b) : a ∈ pal O z :=
  (isClosed_closure.closure_subset_iff.mpr (show {x | planePair O a b x} ⊆ closure (O a) from fun _ h ↦ h.1)) h.2

/-- Main obstruction for a named triple. Four endpoint directions are enough. -/
theorem no_named_triangle {O : Fin 5 → Set ℂ} (ho : ∀ i, IsOpen (O i))
    (hd : Dense (⋃ i, O i)) (hp : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1)
    (hnq : ∀ x, pal O x ≠ univ) {z : ℂ} {A : Fin 3 → Fin 5} {J : Bool → Fin 5}
    (N : Names A J) (inj : Function.Injective A)
    (hc : ∀ m : Fin 3, (planeLink O z).Adj (A (m+1)) (A (m+2))) : False := by
  classical
  have hits := root_ring_hits ho hd hp N inj hc
  let B := ringTrace ho hp z J hits
  obtain ⟨s,i,hG⟩ := B.exists_gap step_pos
  have hrot (n : ℕ) : ∃ i', B.Gap (s+(n:ℝ)*step) i' := by
    induction n with
    | zero => exact ⟨i,by simpa using hG⟩
    | succ n ih =>
      obtain ⟨j,hj⟩ := ih
      exact ⟨!j,by convert hj.flipFwd B using 1; push_cast; ring⟩
  let θ (j : Fin 4) := s + (j.val : ℝ)*step
  choose i' hi using fun j : Fin 4 ↦ hrot j.val
  have hm (j : Fin 4) : ∃ m, A m ∉ pal O (z+dir (θ j)) := by
    by_contra! h
    apply hnq (z+dir (θ j))
    apply eq_univ_of_forall; intro k
    rcases N k with ⟨m,rfl⟩|⟨k,rfl⟩
    · exact h m
    · exact (hi j).both k
  choose miss hmiss using hm
  have hpin (j : Fin 4) := pin_clean_of_missing ho hd hp N (hi j) (hmiss j)
  obtain ⟨j,k,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt miss (by simp)
  let m := miss j
  have heq : miss k = m := he.symm
  have hjk : dir (θ j) ≠ dir (θ k) := by
    intro he
    have hu (n : Fin 4) : θ n ∈ Icc s (s+3*step) := by
      have e : (n.val : ℝ) ≤ 3 := by exact_mod_cast (show n.val ≤ 3 by omega)
      exact ⟨le_add_of_nonneg_right (by positivity [step_pos]), add_le_add_right (mul_le_mul_of_nonneg_right e step_pos.le) s⟩
    have ht := Circle.exp_injOn_Icc (a := s) (b := s+3*step) (by dsimp [step]; linarith [Real.pi_pos])
      (hu j) (hu k) (Subtype.ext he)
    apply hne; apply Fin.ext
    have ev : (j.val : ℝ) = k.val := (mul_left_inj' step_pos.ne').mp (add_left_cancel ht)
    exact_mod_cast ev
  let other := z+dir (θ j)+dir (θ k)
  have hother : ∀ᶠ x in 𝓝 z, x=other → x=z := by
    by_cases h : z = other
    · exact .of_forall fun _ e ↦ e.trans h.symm
    · filter_upwards [eventually_ne_nhds h] with _ e h' using (e h').elim
  have hp1 : ∀ᶠ x in 𝓝 z, planePair O (A (m+1)) (A (m+2)) x → dist x (z+dir (θ j))=1 := hpin j
  have hp2 : ∀ᶠ x in 𝓝 z, planePair O (A (m+1)) (A (m+2)) x → dist x (z+dir (θ k))=1 := heq ▸ hpin k
  have hl : ∀ m, A m ∈ pal O z := by
    intro n; fin_cases n
    · exact label_left (hc 2)
    · exact label_left (hc 0)
    · exact label_left (hc 1)
  obtain ⟨x,hx,h1,h2,h3⟩ := ((mem_closure_iff_frequently.mp (hc m).2).and_eventually (hp1.and (hp2.and hother))).exists
  have hxz : x=z := (two_pins (dir_norm _) (dir_norm _) hjk (h1 hx) (h2 hx)).elim id h3
  rw [hxz] at hx
  rcases hx.2.2 _ (hl m) with h|h
  · exact (pair_distinct m).1 (inj h)
  · exact (pair_distinct m).2 (inj h)

private theorem name_rest : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
    ∃ d e : Fin 5, ∀ k, k = a ∨ k = b ∨ k = c ∨ k = d ∨ k = e := by decide

end HNTop.Triangle

namespace HNTop
open Set Triangle

/-- In every proper dense-open five-coloring with no quintuple ambient palette,
every clean double link is triangle-free. -/
theorem planeLink_cliqueFree_three (O : Fin 5 → Set ℂ) (ho : ∀ i, IsOpen (O i))
    (hd : Dense (⋃ i, O i)) (hp : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1)
    (hnq : ∀ x, Triangle.pal O x ≠ univ) (z : ℂ) : (planeLink O z).CliqueFree 3 := by
  classical
  intro S ⟨hS,hcard⟩
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := S.card_eq_three.mp hcard
  let A : Fin 3 → Fin 5 := ![a,b,c]
  obtain ⟨d,e,hn⟩ := Triangle.name_rest a b c hab hac hbc
  let J (i : Bool) := if i then e else d
  have N : Names A J := by
    intro k; rcases hn k with rfl|rfl|rfl|rfl|rfl
    · exact .inl ⟨0,rfl⟩
    · exact .inl ⟨1,rfl⟩
    · exact .inl ⟨2,rfl⟩
    · exact .inr ⟨false,rfl⟩
    · exact .inr ⟨true,rfl⟩
  have hinj : Function.Injective A := by
    intro i j; fin_cases i <;> fin_cases j <;> simp_all [A, Ne.symm hab, Ne.symm hbc, Ne.symm hac]
  apply no_named_triangle ho hd hp hnq N hinj
  intro m; fin_cases m
  · exact hS (by simp : b ∈ ({a,b,c} : Finset _)) (by simp : c ∈ ({a,b,c} : Finset _)) hbc
  · exact hS (by simp : c ∈ ({a,b,c} : Finset _)) (by simp : a ∈ ({a,b,c} : Finset _)) hac.symm
  · exact hS (by simp : a ∈ ({a,b,c} : Finset _)) (by simp : b ∈ ({a,b,c} : Finset _)) hab

#print axioms planeLink_cliqueFree_three
end HNTop
