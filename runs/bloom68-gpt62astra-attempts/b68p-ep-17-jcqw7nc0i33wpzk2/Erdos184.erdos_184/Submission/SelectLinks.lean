import Submission.LinkData

/-! # Selection of actual links for thick-pair requests (§3)

Only the requests in a finset `I` have been committed. At the next step we
exclude their unordered edges, their endpoints for the current label, and
all reserve vertices already at the endpoint cap.
-/

namespace EG184.SelectLinks

private abbrev ends (t : ℕ × ℕ) : Finset ℕ := {t.1, t.2}
private abbrev key (t : ℕ × ℕ) : Edge := ed t.1 t.2

private def load {n : ℕ} (I : Finset (Fin n)) (a : Fin n → ℕ × ℕ) (v : ℕ) : ℕ :=
  (I.filter fun j => v ∈ ends (a j)).card

private def capped {n : ℕ} (g : Region) (I : Finset (Fin n)) (a : Fin n → ℕ × ℕ) : Finset ℕ :=
  g.R.filter fun v => g.D ≤ load I a v

/-- Double-count incidences of capped vertices with committed links. Each
such vertex accounts for at least `D`, and each link contributes at most two. -/
private theorem capped_card {n : ℕ} (g : Region) (hD : 0 < g.D) (I : Finset (Fin n))
    (a : Fin n → ℕ × ℕ) : (capped g I a).card ≤ 2*n/g.D := by
  apply (Nat.le_div_iff_mul_le hD).mpr
  calc
    (capped g I a).card * g.D ≤ I.card * 2 := by
      apply Finset.card_mul_le_card_mul (fun v j => v ∈ ends (a j))
      · intro v hv; exact (Finset.mem_filter.mp hv).2
      · intro j _
        refine (Finset.card_le_card (t := ends (a j)) ?_).trans Finset.card_le_two
        intro v hv; exact (Finset.mem_filter.mp hv).2
    _ ≤ 2*n := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right 2 (Finset.card_le_univ I)

private def sameEnds {n : ℕ} (I : Finset (Fin n)) (label : Fin n → ℕ)
    (a : Fin n → ℕ × ℕ) (l : ℕ) : Finset ℕ :=
  (I.filter fun j => label j = l).biUnion fun j => ends (a j)

private theorem sameEnds_card {n : ℕ} (I : Finset (Fin n)) (label : Fin n → ℕ)
    (a : Fin n → ℕ × ℕ) (l h : ℕ) (hl : (Finset.univ.filter fun j => label j = l).card ≤ h) :
    (sameEnds I label a l).card ≤ 2*h := by
  let J := I.filter fun j => label j = l
  have hj : J.card ≤ h := (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ I))).trans hl
  calc
    _ ≤ J.card * 2 := J.card_biUnion_le_card_mul _ 2 fun _ _ => Finset.card_le_two
    _ ≤ 2*h := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right 2 hj

set_option exponentiation.threshold 10000 in
/-- The floor in `D` costs at most a factor of two. Even the *floored*
reserve supply strictly exceeds the entire exclusion budget. -/
private theorem budget (g : Region) {n : ℕ} (hn : n ≤ 3*g.s*g.us.card) :
    0 < g.D ∧ n + (2*n/g.D + 2*g.us.card)*g.m < g.m^2 / (2*g.p^50) := by
  have hp := g.hp
  have hp0 : 0 < g.p := by omega
  have hpow (e : ℕ) (he : e ≤ 10000) : g.p^e ≤ g.m :=
    (Nat.pow_le_pow_right hp0 he).trans g.core.p_upper
  have h16 := hpow 16 (by decide)
  have hm0 := (pow_pos hp0 16).trans_le h16
  have hcover : g.m ≤ 2*g.p^16*g.D := Classes.floor_cover (pow_pos hp0 16) h16
  have hs : g.s ≤ g.m := Finset.card_le_card g.core.W_sub
  have hn' : n ≤ 3*g.m*g.p^7 := hn.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hs) g.cls.class_count)
  have hc : 2*n / g.D ≤ 12*g.p^23 := Nat.div_le_of_le_mul (by calc
    2*n ≤ 2*(3*g.m*g.p^7) := Nat.mul_le_mul_left 2 hn'
    _ ≤ 2*(3*(2*g.p^16*g.D)*g.p^7) := by gcongr
    _ = g.D*(12*g.p^23) := by ring)
  have hh : g.us.card ≤ g.p^23 := g.cls.class_count.trans (Nat.pow_le_pow_right hp0 (by decide))
  have hn23 : n ≤ (3*g.p^23)*g.m := by
    rw [Nat.mul_right_comm]; exact hn.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hs) hh)
  have hcoef : 36*g.p^73 ≤ g.m := calc
    _ ≤ g.p*g.p^73 := Nat.mul_le_mul_right _ (by omega)
    _ = g.p^74 := (pow_succ' ..).symm
    _ ≤ g.m := hpow _ (by decide)
  refine ⟨Nat.div_pos h16 (pow_pos hp0 _), ?_⟩
  calc
    n + (2*n/g.D + 2*g.us.card)*g.m ≤ (3*g.p^23)*g.m + (14*g.p^23)*g.m :=
      Nat.add_le_add hn23 (Nat.mul_le_mul_right _ (by omega))
    _ = (17*g.p^23)*g.m := by ring
    _ < (18*g.p^23)*g.m := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos hp0 _)) hm0
    _ ≤ g.m^2 / (2*g.p^50) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by calc
      _ = (36*g.p^73)*g.m := by ring
      _ ≤ g.m*g.m := Nat.mul_le_mul_right _ hcoef
      _ = g.m^2 := (pow_two _).symm)

/-- Forbid every used edge and every unordered pair incident to a blocked
vertex (at most `m` per vertex). Disjointness of the classes orients the
surviving real edge with its first endpoint in `U` and its second in `V`. -/
private theorem pick (g : Region) {U V : Finset ℕ} (hu : U ∈ g.us) (hv : V ∈ g.us)
    (hth : g.Thick U V) (used : Finset Edge) (blocked : Finset ℕ)
    (hroom : used.card + blocked.card*g.m < g.m^2 / (2*g.p^50)) :
    ∃ x ∈ g.R ∩ U, ∃ y ∈ g.R ∩ V,
      ed x y ∈ g.F ∧ ed x y ∉ used ∧ Disjoint ({x,y} : Finset ℕ) blocked := by
  let hit := blocked.biUnion fun v => g.S.image (ed v)
  have hhit : hit.card ≤ blocked.card * g.m :=
    blocked.card_biUnion_le_card_mul _ _ fun _ _ => Finset.card_image_le
  have hsupply := g.res.link_supply hu hv hth.1 hth.2
  obtain ⟨e, he, hfree⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (((Finset.card_union_le used hit).trans (Nat.add_le_add_left hhit _)).trans_lt (hroom.trans_le hsupply))
  obtain ⟨heF, ⟨x,hx,hxe⟩, ⟨y,hy,hye⟩⟩ := Finset.mem_filter.mp he
  have hxy := Finset.disjoint_iff_ne.mp (g.cls.pairwiseDisjoint hu hv hth.1)
    x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2
  obtain rfl := (Sym2.mem_and_mem_iff hxy).mp ⟨hxe,hye⟩
  simp only [Finset.mem_union, not_or] at hfree
  have incident {u w : ℕ} (hb : u ∈ blocked) (hw : w ∈ g.R) : ed u w ∈ hit :=
    Finset.mem_biUnion.mpr ⟨u, hb, Finset.mem_image.mpr ⟨w, g.core.W_sub (g.res.sub hw), rfl⟩⟩
  refine ⟨x, hx, y, hy, heF, hfree.1, Finset.disjoint_left.mpr ?_⟩
  intro v hmem hb
  rcases Finset.mem_insert.mp hmem with rfl | hy'
  · exact hfree.2 (incident hb (Finset.mem_inter.mp hy).1)
  · have hyb : y ∈ blocked := (Finset.mem_singleton.mp hy') ▸ hb
    apply hfree.2
    change ed x y ∈ hit
    rw [show ed x y = ed y x from Sym2.eq_swap]
    exact incident hyb (Finset.mem_inter.mp hx).1

/-- A partial assignment puts no conditions on the function outside `I`. -/
private structure Partial {n : ℕ} (g : Region) (label : Fin n → ℕ) (U V : Fin n → Finset ℕ)
    (I : Finset (Fin n)) (a : Fin n → ℕ × ℕ) : Prop where
  real : ∀ i ∈ I, (a i).1 ∈ g.R ∩ U i ∧ (a i).2 ∈ g.R ∩ V i ∧ key (a i) ∈ g.F
  compat : (I : Set (Fin n)).Pairwise fun i j => key (a i) ≠ key (a j) ∧
    (label i = label j → Disjoint (ends (a i)) (ends (a j)))
  cap : ∀ v, load I a v ≤ g.D

private theorem extend {n : ℕ} {g : Region} {label : Fin n → ℕ} {U V : Fin n → Finset ℕ}
    {I : Finset (Fin n)} {a : Fin n → ℕ × ℕ} {i : Fin n} {t : ℕ × ℕ}
    (hi : i ∉ I) (st : Partial g label U V I a)
    (ht : t.1 ∈ g.R ∩ U i ∧ t.2 ∈ g.R ∩ V i ∧ key t ∈ g.F)
    (he : key t ∉ I.image fun j => key (a j))
    (hd : Disjoint (ends t) (capped g I a ∪ sameEnds I label a (label i))) :
    Partial g label U V (insert i I) (Function.update a i t) := by
  obtain ⟨hcap, hlabel⟩ := Finset.disjoint_union_right.mp hd
  have old (j : Fin n) (hj : j ∈ I) : Function.update a i t j = a j :=
    Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj) t a
  constructor
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simpa only [Function.update_self] using ht
    · simpa only [old j hj] using st.real j hj
  · rw [Finset.coe_insert]
    apply Set.Pairwise.insert
    · intro j hj k hk hne
      simpa only [old j hj, old k hk] using st.compat hj hk hne
    · intro j hj _
      simp only [Function.update_self, old j hj]
      have hej : key t ≠ key (a j) := fun h => he (Finset.mem_image.mpr ⟨j, hj, h.symm⟩)
      have hdis (hl : label i = label j) : Disjoint (ends t) (ends (a j)) :=
        hlabel.mono_right (Finset.subset_biUnion_of_mem (fun k => ends (a k))
          (Finset.mem_filter.mpr ⟨hj, hl.symm⟩))
      exact ⟨⟨hej, hdis⟩, ⟨hej.symm, fun hl => (hdis hl.symm).symm⟩⟩
  · intro v
    have rest : I.filter (fun j => v ∈ ends (Function.update a i t j)) =
        I.filter (fun j => v ∈ ends (a j)) := Finset.filter_congr fun j hj => by rw [old j hj]
    simp only [load, Finset.filter_insert, Function.update_self, rest]
    by_cases hv : v ∈ ends t
    · have hR : ends t ⊆ g.R := Finset.insert_subset (Finset.mem_inter.mp ht.1).1
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp ht.2.1).1)
      have hlt : load I a v < g.D := lt_of_not_ge fun hc =>
        Finset.disjoint_left.mp hcap hv (Finset.mem_filter.mpr ⟨hR hv, hc⟩)
      rw [if_pos hv, Finset.card_insert_of_notMem (fun h => hi (Finset.mem_filter.mp h).1)]
      exact Nat.succ_le_of_lt hlt
    · rw [if_neg hv]; exact st.cap v

end EG184.SelectLinks

namespace EG184

open SelectLinks in
/-- Simultaneously realize all the thick-pair requests by distinct actual
reserve edges, with disjoint endpoints per label and endpoint load at most `D`. -/
theorem hasLinks (g : Region) : HasLinks g := by
  classical
  intro n label U V hn hl pairs
  obtain ⟨hD, hroom⟩ := budget g hn
  have fill (I : Finset (Fin n)) : ∃ a, Partial g label U V I a := by
    induction I using Finset.induction_on with
    | empty => exact ⟨fun _ => (0,0), by constructor <;> simp [load]⟩
    | @insert i I hi ih =>
      obtain ⟨a, st⟩ := ih
      let used := I.image fun j => key (a j)
      let blocked := capped g I a ∪ sameEnds I label a (label i)
      have hused : used.card ≤ n := Finset.card_image_le.trans (by simpa using Finset.card_le_univ I)
      have hblocked : blocked.card ≤ 2*n/g.D + 2*g.us.card := (Finset.card_union_le ..).trans
        (Nat.add_le_add (capped_card g hD I a) (sameEnds_card I label a _ _ (hl _)))
      obtain ⟨hu,hv,hth⟩ := pairs i
      obtain ⟨x,hx,y,hy,he,hfree,hdis⟩ := pick g hu hv hth used blocked
        ((Nat.add_le_add hused (Nat.mul_le_mul_right _ hblocked)).trans_lt hroom)
      exact ⟨_, extend (t := (x,y)) hi st ⟨hx,hy,he⟩ hfree hdis⟩
  obtain ⟨a, st⟩ := fill Finset.univ
  have hc {i j : Fin n} (h : i ≠ j) := st.compat (Finset.mem_univ i) (Finset.mem_univ j) h
  refine ⟨fun i => (a i).1, fun i => (a i).2, fun i => st.real i (Finset.mem_univ i), ?_,
    fun _ _ h => (hc h).2, ?_⟩
  · intro i j he
    by_contra hij
    exact (hc hij).1 he
  · intro v
    simpa only [load, ends, Finset.mem_insert, Finset.mem_singleton, eq_comm] using st.cap v

end EG184
