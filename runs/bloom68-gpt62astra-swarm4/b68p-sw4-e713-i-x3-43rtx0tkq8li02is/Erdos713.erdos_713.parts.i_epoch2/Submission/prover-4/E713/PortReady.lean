import Submission.E713.PortData

/-! Readiness of hubs in an asymptotically extremal linear support graph. -/

open Filter SimpleGraph Finset
open scoped Classical BigOperators Topology

noncomputable section
namespace E713.Port

variable {V : Type*} [Fintype V]

/-- A fresh flag at `y`, including its six private simple length-three paths.
The taboo set is allowed to contain the hub itself. -/
def Ready (U : SimpleGraph V) (y : V) : Prop :=
  ∀ W : Finset V, W.card ≤ 1000 → ∃ a b c : V,
    a ∉ W ∧ b ∉ W ∧ c ∉ W ∧ a ≠ y ∧ b ≠ y ∧ c ≠ y ∧
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ U.Adj y a ∧ U.Adj y b ∧ U.Adj a c ∧
    ∃ f g : Fin 6 → V, Function.Injective (Sum.elim f g) ∧
      ∀ i, f i ∉ W ∧ g i ∉ W ∧ f i ≠ y ∧ g i ≠ y ∧
        f i ≠ a ∧ g i ≠ a ∧ f i ≠ b ∧ g i ≠ b ∧ f i ≠ c ∧ g i ≠ c ∧
        U.Adj b (f i) ∧ U.Adj (f i) (g i) ∧ U.Adj (g i) c

namespace ReadyProof

private abbrev Linear (U : SimpleGraph V) : Prop := ∀ a b : V, a ≠ b → C U a b ≤ 1

/-- Ordered pairs of interiors of length-three paths. When `b ≠ c`, all four
vertices are distinct. -/
private def paths (U : SimpleGraph V) (b c : V) : Finset (V × V) :=
  univ.filter fun p => p.1 ≠ c ∧ p.2 ≠ b ∧ U.Adj b p.1 ∧ U.Adj p.1 p.2 ∧ U.Adj p.2 c

private theorem mem_paths {U : SimpleGraph V} {b c x z : V} :
    (x,z) ∈ paths U b c ↔ x ≠ c ∧ z ≠ b ∧ U.Adj b x ∧ U.Adj x z ∧ U.Adj z c := by
  simp [paths]

private theorem common_unique {U : SimpleGraph V} (hlin : Linear U)
    {x y p q : V} (hxy : x ≠ y) (hxp : U.Adj x p) (hyp : U.Adj y p)
    (hxq : U.Adj x q) (hyq : U.Adj y q) : p = q := by
  apply Finset.card_le_one_iff.mp (hlin x y hxy)
  · simpa [C] using And.intro hxp hyp
  · simpa [C] using And.intro hxq hyq

/-- The two projections are separately injective. Their images need not be
apart, hence the factor two in the transversal bound below. -/
private theorem path_inj {U : SimpleGraph V} (hlin : Linear U) (b c : V) :
    Set.InjOn Prod.fst (paths U b c : Set (V × V)) ∧
    Set.InjOn Prod.snd (paths U b c : Set (V × V)) := by
  constructor
  · rintro ⟨x,z⟩ h ⟨x',z'⟩ h' (rfl : x = x')
    obtain ⟨hxc, _, _, hxz, hzc⟩ := mem_paths.mp h
    obtain ⟨_, _, _, hxz', hzc'⟩ := mem_paths.mp h'
    exact Prod.ext rfl (common_unique hlin hxc hxz hzc.symm hxz' hzc'.symm)
  · rintro ⟨x,z⟩ h ⟨x',z'⟩ h' (rfl : z = z')
    obtain ⟨_, hzb, hbx, hxz, _⟩ := mem_paths.mp h
    obtain ⟨_, _, hbx', hxz', _⟩ := mem_paths.mp h'
    exact Prod.ext (common_unique hlin hzb hxz.symm hbx hxz'.symm hbx') rfl

private theorem fresh_path {U : SimpleGraph V} (hlin : Linear U) {b c : V}
    (W : Finset V) (h : 2 * W.card < (paths U b c).card) :
    ∃ p ∈ paths U b c, p.1 ∉ W ∧ p.2 ∉ W := by
  classical
  let s := paths U b c
  let A := s.filter (fun p => p.1 ∈ W)
  let B := s.filter (fun p => p.2 ∈ W)
  by_contra! hf
  have hcov : s ⊆ A ∪ B := by
    intro p hp
    by_cases hx : p.1 ∈ W
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hx⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,hf p hp hx⟩)
  obtain ⟨hin₁,hin₂⟩ := path_inj hlin b c
  have hA : A.card ≤ W.card := card_le_card_of_injOn Prod.fst
    (fun _ h' => (mem_filter.mp h').2) (hin₁.mono (by exact_mod_cast filter_subset _ _))
  have hB : B.card ≤ W.card := card_le_card_of_injOn Prod.snd
    (fun _ h' => (mem_filter.mp h').2) (hin₂.mono (by exact_mod_cast filter_subset _ _))
  have ht := (card_le_card hcov).trans (card_union_le A B)
  change 2 * W.card < s.card at h
  omega

private theorem pack {U : SimpleGraph V} (hlin : Linear U) {b c : V}
    (k : ℕ) (W : Finset V) (h : 2 * (W.card + 2*k) < (paths U b c).card) :
    ∃ f g : Fin k → V, Function.Injective (Sum.elim f g) ∧
      ∀ i, f i ∉ W ∧ g i ∉ W ∧ (f i, g i) ∈ paths U b c := by
  classical
  induction k generalizing W with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => isEmptyElim i, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨⟨u,v⟩, huv, hu, hv⟩ := fresh_path hlin W (by omega : 2 * W.card < (paths U b c).card)
    let W' := insert u (insert v W)
    have hW' : W'.card ≤ W.card + 2 := by
      dsimp [W']; have := card_insert_le u (insert v W); have := card_insert_le v W; omega
    obtain ⟨f,g,hin,hfg⟩ := ih W' (by omega)
    have hfw (i) := (hfg i).1
    have hgw (i) := (hfg i).2.1
    simp only [W', mem_insert, not_or] at hfw hgw
    refine ⟨Fin.cons u f, Fin.cons v g, Sum.elim_injective.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · exact Fin.cons_injective_of_injective (by rintro ⟨i,rfl⟩; exact (hfw i).1 rfl)
        (Sum.elim_injective.mp hin).1
    · exact Fin.cons_injective_of_injective (by rintro ⟨i,rfl⟩; exact (hgw i).2.1 rfl)
        (Sum.elim_injective.mp hin).2.1
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · exact (mem_paths.mp huv).2.2.2.1.ne
      · exact Ne.symm (hgw _).1
      · exact (hfw _).2.1
      · exact (Sum.elim_injective.mp hin).2.2 _ _
    · exact Fin.cases ⟨hu, hv, huv⟩ fun i => ⟨(hfw i).2.2, (hgw i).2.2, (hfg i).2.2⟩

private def pin (U : SimpleGraph V) (W : Finset V) (y a b c : V) : Prop :=
    a ∉ W ∧ b ∉ W ∧ c ∉ W ∧ a ≠ y ∧ b ≠ y ∧ c ≠ y ∧
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ U.Adj y a ∧ U.Adj y b ∧ U.Adj a c

private theorem ready_of_rich_pins {U : SimpleGraph V} (hlin : Linear U) {y : V}
    (h : ∀ W : Finset V, W.card ≤ 1000 → ∃ a b c, pin U W y a b c ∧
      3000 < (paths U b c).card) : Ready U y := by
  classical
  intro W hW
  obtain ⟨a,b,c,⟨haW,hbW,hcW,hay,hby,hcy,hab,hac,hbc,hya,hyb,hac'⟩,hcard⟩ := h W hW
  refine ⟨a,b,c,haW,hbW,hcW,hay,hby,hcy,hab,hac,hbc,hya,hyb,hac',?_⟩
  let W' := insert y (insert a W)
  have hW' : W'.card ≤ W.card + 2 := by
    dsimp [W']; have := card_insert_le y (insert a W); have := card_insert_le a W; omega
  obtain ⟨f,g,hin,hfg⟩ := pack hlin 6 W' (by omega : 2 * (W'.card + 2*6) < (paths U b c).card)
  refine ⟨f,g,hin,fun i => ?_⟩
  obtain ⟨hf,hg,hp⟩ := hfg i
  simp only [W', mem_insert, not_or] at hf hg
  obtain ⟨hfc,hgb,hbf,hfg',hgc⟩ := mem_paths.mp hp
  exact ⟨hf.2.2,hg.2.2,hf.1,hg.1,hf.2.1,hg.2.1,hbf.ne.symm,hgb,hfc,hgc.ne,hbf,hfg',hgc⟩

/-- Each path with a weak pair of endpoints contributes one unit, indexed in
both ways: by the endpoint pair `q` and by the ordered interior pair `p`. -/
private def token (U : SimpleGraph V) (q p : V × V) : ℝ :=
  if p ∈ paths U q.1 q.2 ∧ (paths U q.1 q.2).card ≤ 3000 then 1 else 0

private theorem token_nonneg (U : SimpleGraph V) (q p : V × V) : 0 ≤ token U q p := by
  unfold token; split <;> norm_num

private def hubScore (U : SimpleGraph V) (y : V) : ℝ := ∑ a, ∑ q, token U q (y,a)

private theorem score_nonneg (U : SimpleGraph V) (y : V) : 0 ≤ hubScore U y :=
  sum_nonneg (fun a _ => sum_nonneg fun q _ => token_nonneg U q (y,a))

private theorem score_budget (U : SimpleGraph V) :
    ∑ y, hubScore U y ≤ 3000 * (Fintype.card V : ℝ)^2 := by
  classical
  have hb (q : V × V) : ∑ p, token U q p ≤ 3000 := by
    by_cases h : (paths U q.1 q.2).card ≤ 3000
    · simp [token, h]
    · simp only [token, h, and_false, if_false, sum_const_zero]; norm_num
  calc ∑ y, hubScore U y = ∑ p : V × V, ∑ q, token U q p := (Fintype.sum_prod_type (fun p : V × V => ∑ q, token U q p)).symm
    _ = ∑ q : V × V, ∑ p, token U q p := sum_comm
    _ ≤ ∑ _ : V × V, (3000 : ℝ) := sum_le_sum (fun q _ => hb q)
    _ = _ := by simp [pow_two]; ring

private theorem bound_sum (s : Finset V) {n c : ℝ} {f : V → ℝ} (hn : n ≤ s.card)
    (hc : 0 ≤ c) (hf : ∀ x, 0 ≤ f x) (hs : ∀ x ∈ s, c ≤ f x) : n*c ≤ ∑ x, f x :=
  calc n*c ≤ (s.card : ℝ)*c := mul_le_mul_of_nonneg_right hn hc
    _ = ∑ _ ∈ s, c := by simp
    _ ≤ ∑ x ∈ s, f x := sum_le_sum hs
    _ ≤ ∑ x, f x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hf x)

private def low (U : SimpleGraph V) (r : ℝ) : Finset V :=
  univ.filter fun a => (U.degree a : ℝ) < 4*r

omit [Fintype V] in
private theorem lose {s t : Finset V} : (s.card : ℝ) ≤ ((s \ t).card : ℝ) + t.card := by
  exact_mod_cast (card_le_card_sdiff_add_card (s := s) (t := t))

/-- A failed hub having at least `2r` non-low neighbors charges `r³` weak
paths. Here the taboo set may depend on the hub, but not on each path. -/
private theorem score_charge {U : SimpleGraph V} (hlin : Linear U) {y : V} {r : ℝ}
    (hr : 1002 ≤ r) (hy : ¬Ready U y)
    (hmany : 2*r ≤ ((U.neighborFinset y \ low U r).card : ℝ)) : r^3 ≤ hubScore U y := by
  classical
  have h := mt (ready_of_rich_pins hlin (y := y)) hy
  push Not at h
  obtain ⟨W,hW,hno⟩ := h
  have hWr : (W.card : ℝ) ≤ 1000 := by exact_mod_cast hW
  let A := (U.neighborFinset y \ low U r) \ W
  have hA : r ≤ A.card := by
    have := lose (s := U.neighborFinset y \ low U r) (t := W)
    dsimp [A]; linarith
  have hNy : 2*r ≤ ((U.neighborFinset y).card : ℝ) :=
    hmany.trans (by exact_mod_cast card_le_card (sdiff_subset (s := U.neighborFinset y) (t := low U r)))
  rw [show r^3 = r*(r*r) by ring, hubScore]
  simp_rw [Fintype.sum_prod_type]
  apply bound_sum A hA (mul_self_nonneg r)
    (fun a => sum_nonneg fun b _ => sum_nonneg fun c _ => token_nonneg U (b,c) (y,a))
  intro a ha
  obtain ⟨ha',haW⟩ := mem_sdiff.mp ha
  obtain ⟨hay,haL⟩ := mem_sdiff.mp ha'
  have hya := (U.mem_neighborFinset y a).mp hay
  have hNa : 4*r ≤ ((U.neighborFinset a).card : ℝ) := by
    simpa [low] using haL
  let B := U.neighborFinset y \ insert a W
  have hB : r ≤ B.card := by
    have hi : ((insert a W).card : ℝ) ≤ W.card + 1 := by exact_mod_cast card_insert_le a W
    have := lose (s := U.neighborFinset y) (t := insert a W)
    dsimp [B]; linarith
  apply bound_sum B hB (by linarith) (fun b => sum_nonneg fun c _ => token_nonneg U (b,c) (y,a))
  intro b hb
  obtain ⟨hby,hb'⟩ := mem_sdiff.mp hb
  have hyb := (U.mem_neighborFinset y b).mp hby
  simp only [mem_insert, not_or] at hb'
  let D := U.neighborFinset a \ insert b (insert y W)
  have hD : r ≤ D.card := by
    have hi : ((insert b (insert y W)).card : ℝ) ≤ (insert y W).card + 1 := by exact_mod_cast card_insert_le b (insert y W)
    have hi' : ((insert y W).card : ℝ) ≤ W.card + 1 := by exact_mod_cast card_insert_le y W
    have := lose (s := U.neighborFinset a) (t := insert b (insert y W))
    dsimp [D]; linarith
  rw [←mul_one r]
  apply bound_sum D hD zero_le_one (fun c => token_nonneg U (b,c) (y,a))
  intro c hc
  obtain ⟨hca,hc'⟩ := mem_sdiff.mp hc
  have hac := (U.mem_neighborFinset a c).mp hca
  simp only [mem_insert, not_or] at hc'
  have hp : pin U W y a b c := ⟨haW,hb'.2,hc'.2.2,hya.ne.symm,hyb.ne.symm,hc'.2.1,
    Ne.symm hb'.1,hac.ne,Ne.symm hc'.1,hya,hyb,hac⟩
  have hcard := hno a b c hp
  have hp' : (y,a) ∈ paths U b c := mem_paths.mpr ⟨Ne.symm hc'.2.1,Ne.symm hb'.1,hyb.symm,hya,hac⟩
  simp [token,hp',hcard]

private theorem neighbor_mass (U : SimpleGraph V) (L : Finset V) :
    ∑ y, ((U.neighborFinset y ∩ L).card : ℝ) = ∑ a ∈ L, (U.degree a : ℝ) := by
  classical
  have hn (y) : U.neighborFinset y ∩ L = L.filter (U.Adj y) := by ext; simp [and_comm]
  have hf (a) : univ.filter (fun y => U.Adj y a) = U.neighborFinset a := by
    ext y; simp [adj_comm]
  simp_rw [hn, ←sum_boole]
  rw [sum_comm]
  simp_rw [sum_boole, hf, card_neighborFinset_eq_degree]

/-- Chebyshev applied to low neighbors, plus the global weak-path budget. No
maximum-degree assumption is needed for the bad-hub bound. -/
private theorem fail_bound (U : SimpleGraph V) (hlin : Linear U) (r : ℝ) (hr : 1002 ≤ r) :
    ((univ.filter (fun y => ¬Ready U y)).card : ℝ) ≤
      3 * ((low U r).card : ℝ) + 3000 * (Fintype.card V : ℝ)^2 / r^3 := by
  classical
  let L := low U r
  let B := univ.filter (fun y => 2*r ≤ ((U.neighborFinset y ∩ L).card : ℝ))
  let S := univ.filter (fun y => ¬Ready U y ∧ 2*r ≤ ((U.neighborFinset y \ L).card : ℝ))
  have hB : (B.card : ℝ) * (2*r) ≤ L.card * (4*r) := by
    calc _ ≤ ∑ y, ((U.neighborFinset y ∩ L).card : ℝ) :=
            bound_sum B le_rfl (by linarith) (fun _ => by positivity) fun _ hy => (mem_filter.mp hy).2
      _ = ∑ a ∈ L, (U.degree a : ℝ) := neighbor_mass U L
      _ ≤ ∑ _ ∈ L, 4*r := sum_le_sum fun a ha => le_of_lt (by simpa [L,low] using ha)
      _ = _ := by simp
  have hB' : (B.card : ℝ) ≤ 2*L.card := by
    apply le_of_mul_le_mul_right (a := 2*r) _ (by linarith)
    linarith
  have hS : (S.card : ℝ) * r^3 ≤ 3000 * (Fintype.card V : ℝ)^2 := by
    calc _ ≤ ∑ y, hubScore U y := bound_sum S le_rfl (by positivity) (score_nonneg U) fun y hy =>
          score_charge hlin hr (mem_filter.mp hy).2.1 (mem_filter.mp hy).2.2
      _ ≤ _ := score_budget U
  have cov : univ.filter (fun y => ¬Ready U y) ⊆ L ∪ B ∪ S := by
    intro y hy
    by_cases hL : y ∈ L
    · exact mem_union_left _ (mem_union_left _ hL)
    by_cases hb : y ∈ B
    · exact mem_union_left _ (mem_union_right _ hb)
    apply mem_union_right _
    have hd : 4*r ≤ (U.degree y : ℝ) := by simpa [L,low] using hL
    have hi : ((U.neighborFinset y ∩ L).card : ℝ) < 2*r := by simpa [B] using hb
    have he : ((U.neighborFinset y ∩ L).card : ℝ) + (U.neighborFinset y \ L).card = U.degree y := by
      exact_mod_cast (card_inter_add_card_sdiff (U.neighborFinset y) L).trans (card_neighborFinset_eq_degree ..)
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2, by linarith⟩
  have htot : (univ.filter (fun y => ¬Ready U y)).card ≤ L.card + B.card + S.card :=
    (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have htot' : ((univ.filter (fun y => ¬Ready U y)).card : ℝ) ≤ L.card + B.card + S.card := by exact_mod_cast htot
  have hS' := (le_div_iff₀ (show 0 < r^3 by positivity)).mpr hS
  change _ ≤ 3 * (L.card : ℝ) + _
  linarith

private def variance (U : SimpleGraph V) (d : ℝ) : ℝ := ∑ v, ((U.degree v : ℝ) - d)^2

private theorem variance_nonneg (U : SimpleGraph V) (d : ℝ) : 0 ≤ variance U d :=
  sum_nonneg fun _ _ => sq_nonneg _

private theorem fail_fraction (U : SimpleGraph V) (hlin : Linear U) (d : ℝ)
    (hm : (Fintype.card V : ℝ) = d^2) (hd : 1002 ≤ d/8) :
    ((univ.filter (fun y => ¬Ready U y)).card : ℝ) / Fintype.card V ≤
      12 * (variance U d / (Fintype.card V : ℝ)^2) + 1536000 / d := by
  classical
  have hd' : 0 < d := by linarith
  have hL : ((low U (d/8)).card : ℝ) * (d/2)^2 ≤ variance U d :=
    bound_sum _ le_rfl (sq_nonneg _) (fun _ => sq_nonneg _) fun a ha => by
      have ha' : (U.degree a : ℝ) < 4*(d/8) := (mem_filter.mp ha).2
      have hh := sq_le_sq' (a := d/2) (b := d - U.degree a) (by linarith) (by linarith)
      linarith only [hh]
  have hL' : ((low U (d/8)).card : ℝ) ≤ 4 * variance U d / d^2 :=
    (le_div_iff₀ (sq_pos_of_pos hd')).mpr (by linarith only [hL])
  have hbad := fail_bound U hlin (d/8) hd
  rw [hm] at hbad ⊢
  calc _ ≤ (3*(4*variance U d/d^2) + 3000*(d^2)^2/(d/8)^3)/d^2 := by
          gcongr
          linarith only [hbad,hL']
    _ = _ := by field_simp; ring

private theorem sum_neighbors (U : SimpleGraph V) (f : V → ℝ) :
    (∑ x, ∑ v ∈ U.neighborFinset x, f v) = ∑ v, (U.degree v : ℝ)*f v := by
  classical
  simp_rw [neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  have hf : univ.filter (fun x => U.Adj x v) = U.neighborFinset v := by
    ext; simp [adj_comm]
  rw [← sum_filter, sum_const, hf, card_neighborFinset_eq_degree, nsmul_eq_mul]

/- Count ordered wedges, including the diagonal. For distinct endpoints there
is at most one center, and the diagonal contributes precisely the darts. -/
private theorem moment (U : SimpleGraph V) (hlin : Linear U) :
    (∑ v, (U.degree v : ℝ)^2) ≤ (Fintype.card V : ℝ)^2 + Darts U := by
  classical
  have hrow (x : V) : ∑ y, (C U y x : ℝ) ≤ (Fintype.card V : ℝ) + U.degree x := by
    calc _ ≤ ∑ y, ((1 : ℝ) + if y = x then U.degree x else 0) := by
            apply sum_le_sum; intro y _
            by_cases he : y = x
            · subst y; simp [C]
            · simpa [he] using (show (C U y x : ℝ) ≤ 1 by exact_mod_cast hlin y x he)
      _ = _ := by simp [sum_add_distrib]
  calc ∑ v, (U.degree v : ℝ)^2 = ∑ x, ∑ v ∈ U.neighborFinset x, (U.degree v : ℝ) := by
          simp only [sum_neighbors, pow_two]
    _ = ∑ x, ∑ y, (C U y x : ℝ) := sum_congr rfl fun x _ => (neighbor_mass U (U.neighborFinset x)).symm
    _ ≤ ∑ x, ((Fintype.card V : ℝ) + U.degree x) := sum_le_sum fun x _ => hrow x
    _ = _ := by simp [Darts, sum_add_distrib, pow_two]

private theorem variance_upper (U : SimpleGraph V) (hlin : Linear U) (d : ℝ)
    (hd : d^2 = (Fintype.card V : ℝ)) :
    variance U d ≤ 2*(Fintype.card V : ℝ)^2 + Darts U - (2*d)*Darts U := by
  have he : variance U d = (∑ v, (U.degree v : ℝ)^2) - (2*d)*Darts U + Fintype.card V * d^2 := by
    simp only [variance, sub_sq', sum_add_distrib, sum_sub_distrib, Darts, Nat.cast_sum, mul_assoc,
      sum_const, card_univ, nsmul_eq_mul, mul_sum]
    ring_nf
  rw [he, hd]
  linarith only [moment U hlin]

private def clip (U : SimpleGraph V) (d : ℝ) : SimpleGraph V where
  Adj a b := U.Adj a b ∧ (U.degree a : ℝ) ≤ 2*d ∧ (U.degree b : ℝ) ≤ 2*d
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem clip_le (U : SimpleGraph V) (d : ℝ) : clip U d ≤ U := fun _ _ h => h.1

private theorem clip_cap (U : SimpleGraph V) (d : ℝ) (hd : 0 ≤ d) (a : V) :
    ((clip U d).degree a : ℝ) ≤ 2*d := by
  classical
  by_cases ha : (U.degree a : ℝ) ≤ 2*d
  · exact le_trans (by exact_mod_cast degree_le_of_le (v := a) (clip_le U d)) ha
  · have hn : (clip U d).neighborFinset a = ∅ := by
      ext b; rw [(clip U d).mem_neighborFinset a b]; simp [clip,ha]
    rw [←card_neighborFinset_eq_degree, hn]; simpa using (show 0 ≤ 2*d by linarith)

/-- Dart loss is at most twice the degree mass on the clipped vertices. Each
clipped vertex has `d * deg ≤ 2*(deg-d)²`. -/
private theorem clip_loss_bound (U : SimpleGraph V) (d : ℝ) (hd : 0 ≤ d) :
    ((Darts U : ℝ) - Darts (clip U d)) * d ≤ 4 * variance U d := by
  classical
  let H := univ.filter (fun a => 2*d < (U.degree a : ℝ))
  let T := clip U d
  have hv (v : V) : (U.degree v : ℝ) - T.degree v ≤
      (if v ∈ H then (U.degree v : ℝ) else 0) + (U.neighborFinset v ∩ H).card := by
    by_cases hh : v ∈ H
    · rw [if_pos hh]; linarith [Nat.cast_nonneg (α := ℝ) (T.degree v),
        Nat.cast_nonneg (α := ℝ) (U.neighborFinset v ∩ H).card]
    · have hdeg : (U.degree v : ℝ) ≤ 2*d := by simpa [H] using hh
      have hn : T.neighborFinset v = U.neighborFinset v \ H := by
        ext x; rw [T.mem_neighborFinset v x]; simp [T, clip, H, hdeg]
      rw [if_neg hh,zero_add, ←card_neighborFinset_eq_degree T v, hn]
      have he : ((U.neighborFinset v ∩ H).card : ℝ) + (U.neighborFinset v \ H).card = U.degree v := by
        exact_mod_cast (card_inter_add_card_sdiff (U.neighborFinset v) H).trans (card_neighborFinset_eq_degree ..)
      linarith
  have hsum : (Darts U : ℝ) - Darts T ≤ 2 * ∑ v ∈ H, (U.degree v : ℝ) := by
    calc _ = ∑ v, ((U.degree v : ℝ) - T.degree v) := by simp [Darts,sum_sub_distrib]
      _ ≤ ∑ v, ((if v ∈ H then (U.degree v : ℝ) else 0) + (U.neighborFinset v ∩ H).card) :=
        sum_le_sum fun v _ => hv v
      _ = _ := by rw [sum_add_distrib, ←sum_filter, neighbor_mass]; simp; ring
  have hmass : (∑ v ∈ H, (U.degree v : ℝ)) * d ≤ 2 * variance U d := by
    rw [sum_mul,variance,mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ H) (fun v _ _ => by positivity))
    apply sum_le_sum
    intro v hv
    have hh : 2*d < (U.degree v : ℝ) := (mem_filter.mp hv).2
    nlinarith only [mul_nonneg (show 0 ≤ (U.degree v : ℝ) - 2*d by linarith)
      (show 0 ≤ 2*(U.degree v : ℝ) - d by linarith)]
  have hh := mul_le_mul_of_nonneg_right hsum hd
  change ((Darts U : ℝ) - Darts T) * d ≤ _
  linarith only [hh,hmass]

private theorem darts_mono {T U : SimpleGraph V} (h : T ≤ U) : Darts T ≤ Darts U :=
  sum_le_sum (fun _ _ => degree_le_of_le h)

end ReadyProof
open ReadyProof

/-- Clip every edge incident to a vertex of degree greater than twice the
square-root scale, retaining all vertices (including new isolates). -/
def readyTrim (U : SimpleGraph V) : SimpleGraph V := clip U (Real.sqrt (Fintype.card V))

theorem readyTrim_le (U : SimpleGraph V) : readyTrim U ≤ U := clip_le ..

theorem readyTrim_degree_le (U : SimpleGraph V) (v : V) :
    ((readyTrim U).degree v : ℝ) ≤ 2 * Real.sqrt (Fintype.card V) := clip_cap _ _ (Real.sqrt_nonneg _) _

/-- Codegree cannot increase under same-vertex edge deletion. -/
theorem ready_C_mono {T U : SimpleGraph V} (h : T ≤ U) (a b : V) : C T a b ≤ C U a b := by
  have sub (v : V) : T.neighborFinset v ⊆ U.neighborFinset v := by
    intro x hx; exact (U.mem_neighborFinset v x).mpr (h ((T.mem_neighborFinset v x).mp hx))
  exact card_le_card (inter_subset_inter (sub a) (sub b))

section Sequences
variable {m : ℕ → ℕ} (U : ∀ i, SimpleGraph (Fin (m i))) (hm : Tendsto m atTop atTop)
    (hdense : Tendsto (fun i => (Darts (U i) : ℝ) / (m i * Real.sqrt (m i))) atTop (𝓝 1))
    (hlin : ∀ i, ∀ a b : Fin (m i), a ≠ b → C (U i) a b ≤ 1)

include hm hdense hlin in
/-- Degree concentration at the square-root scale, from ordered wedge counting. -/
theorem degreeVariance_tendsto_zero :
    Tendsto (fun i => (∑ v, (((U i).degree v : ℝ) - Real.sqrt (m i))^2) / (m i : ℝ)^2) atTop (𝓝 0) := by
  let d := fun i => Real.sqrt (m i)
  let f := fun i => (Darts (U i) : ℝ) / (m i * d i)
  change Tendsto f atTop (𝓝 1) at hdense
  change Tendsto (fun i => variance (U i) (d i) / (m i : ℝ)^2) atTop (𝓝 0)
  have hd : Tendsto d atTop atTop := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
  have hlim : Tendsto (fun i => 2 + f i / d i - 2*f i) atTop (𝓝 0) := by
    simpa using ((hdense.div_atTop hd).const_add 2).sub (hdense.const_mul 2)
  apply squeeze_zero' (.of_forall fun i => div_nonneg (variance_nonneg ..) (sq_nonneg _)) _ hlim
  filter_upwards [hd.eventually_gt_atTop 0] with i hi
  have e : (d i)^2 = (m i : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hu := variance_upper (U i) (hlin i) (d i) (by simpa only [Fintype.card_fin] using e)
  rw [Fintype.card_fin] at hu
  calc _ ≤ (2*(m i : ℝ)^2 + Darts (U i) - (2*d i)*Darts (U i)) / (m i : ℝ)^2 :=
          div_le_div_of_nonneg_right hu (sq_nonneg _)
    _ = _ := by dsimp only [f]; rw [←e]; field_simp

include hm hdense hlin in
/-- Almost every hub is ready; this also applies directly to an *untrimmed*
near-extremal linear graph. -/
theorem notReady_tendsto_zero :
    Tendsto (fun i => ((univ.filter (fun y => ¬Ready (U i) y)).card : ℝ) / (m i : ℝ)) atTop (𝓝 0) := by
  let d := fun i => Real.sqrt (m i)
  have hd : Tendsto d atTop atTop := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
  have hv := degreeVariance_tendsto_zero U hm hdense hlin
  change Tendsto (fun i => variance (U i) (d i) / (m i : ℝ)^2) atTop (𝓝 0) at hv
  have hlim : Tendsto (fun i => 12 * (variance (U i) (d i) / (m i : ℝ)^2) + 1536000 / d i) atTop (𝓝 0) := by
    simpa using (hv.const_mul 12).add (tendsto_const_nhds.div_atTop hd)
  apply squeeze_zero' (.of_forall fun _ => by positivity) _ hlim
  filter_upwards [hd.eventually_ge_atTop 8016] with i hi
  have e : (m i : ℝ) = (d i)^2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  simpa only [Fintype.card_fin] using fail_fraction (U i) (hlin i) (d i)
    (by simpa only [Fintype.card_fin] using e) (by linarith)

include hm hdense hlin in
/-- Trimming at the constant cap costs `o(m√m)` darts. -/
theorem readyTrim_loss :
    Tendsto (fun i => ((Darts (U i) : ℝ) - Darts (readyTrim (U i))) /
      (m i * Real.sqrt (m i))) atTop (𝓝 0) := by
  let d := fun i => Real.sqrt (m i)
  have hd : Tendsto d atTop atTop := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
  have hv := degreeVariance_tendsto_zero U hm hdense hlin
  change Tendsto (fun i => variance (U i) (d i) / (m i : ℝ)^2) atTop (𝓝 0) at hv
  have hlim : Tendsto (fun i => 4 * (variance (U i) (d i) / (m i : ℝ)^2)) atTop (𝓝 0) := by
    simpa using hv.const_mul 4
  apply squeeze_zero' (.of_forall fun i => div_nonneg (sub_nonneg.mpr (by
    exact_mod_cast darts_mono (readyTrim_le (U i)))) (by positivity)) _ hlim
  filter_upwards [hd.eventually_gt_atTop 0] with i hi
  have e : (d i)^2 = (m i : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hb := clip_loss_bound (U i) (d i) hi.le
  have he : readyTrim (U i) = clip (U i) (d i) := by simp only [readyTrim,d,Fintype.card_fin]
  simp only [he]
  change ((Darts (U i) : ℝ) - Darts (clip (U i) (d i))) / (m i * d i) ≤ _
  calc _ = (((Darts (U i) : ℝ) - Darts (clip (U i) (d i))) * d i) / (m i : ℝ)^2 := by
          rw [←e]; field_simp
    _ ≤ (4 * variance (U i) (d i)) / (m i : ℝ)^2 := div_le_div_of_nonneg_right hb (sq_nonneg _)
    _ = _ := by ring

include hm hdense hlin in
/-- A same-vertex near-extremal linear support admits a square-root degree cap
with all but `o(m)` hubs ready in the capped graph itself. -/
theorem exists_trim_ready :
    ∃ T : ∀ i, SimpleGraph (Fin (m i)), (∀ i, T i ≤ U i) ∧
      (∀ i v, ((T i).degree v : ℝ) ≤ 2 * Real.sqrt (m i)) ∧
      Tendsto (fun i => (Darts (T i) : ℝ) / (m i * Real.sqrt (m i))) atTop (𝓝 1) ∧
      Tendsto (fun i => ((univ.filter (fun y => ¬Ready (T i) y)).card : ℝ) / (m i : ℝ)) atTop (𝓝 0) := by
  let T := fun i => readyTrim (U i)
  have hsub i : T i ≤ U i := readyTrim_le _
  have hlin' i (a b : Fin (m i)) (hne : a ≠ b) := (ready_C_mono (hsub i) a b).trans (hlin i a b hne)
  have hden' : Tendsto (fun i => (Darts (T i) : ℝ) / (m i * Real.sqrt (m i))) atTop (𝓝 1) := by
    have h := hdense.sub (readyTrim_loss U hm hdense hlin)
    simpa only [sub_div, sub_sub_cancel, sub_zero] using h
  exact ⟨T,hsub,fun i v => by simpa only [Fintype.card_fin] using readyTrim_degree_le (U i) v,
    hden',notReady_tendsto_zero T hm hden' hlin'⟩

end Sequences
end E713.Port
