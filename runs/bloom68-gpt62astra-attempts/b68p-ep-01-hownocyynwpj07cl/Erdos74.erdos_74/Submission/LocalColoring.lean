import FormalConjecturesUtil

/-!
# A local obstruction to infinite chromatic number

We represent a finite set of edges by labels, with `L` and `R` giving their endpoints.
For a binary vertex labeling an edge is *bad* if its endpoints have the same label.
Deleting the bad edges leaves a bipartite graph.

The argument has two steps:

* `certificate`: in a graph covered by a bounded number of balls of bounded radius,
  failure to admit a labeling with fewer than `k` bad edges has a bounded-size witness.
* `four_aux`: given the hereditary bounds `Local` and an initial labeling with at most
  `k` bad edges, one can properly four-color the graph using just two colors far from
  the bad edges. The certificate bound lets us reduce `k` on a neighborhood of the
  bad edges, and a distance layer provides a place to glue colorings.

Finally, `slow` is a divergent vertex-count budget small enough to enforce `Local`.
-/

namespace Erdos74.Obstruction
noncomputable section
open Classical Finset
variable {ι V γ : Type*} (L R : ι → V)

/-- Endpoints of the labelled edges. -/
def ends (E : Finset ι) : Finset V := E.image L ∪ E.image R

theorem card_ends (E : Finset ι) : (ends L R E).card ≤ 2 * E.card := by
  have h₁ := card_image_le (s := E) (f := L)
  have h₂ := card_image_le (s := E) (f := R)
  have h₃ := card_union_le (E.image L) (E.image R)
  unfold ends; omega

theorem left_end {E : Finset ι} {e : ι} (h : e ∈ E) : L e ∈ ends L R E :=
  mem_union_left _ (mem_image_of_mem _ h)
theorem right_end {E : Finset ι} {e : ι} (h : e ∈ E) : R e ∈ ends L R E :=
  mem_union_right _ (mem_image_of_mem _ h)

def Good (E : Finset ι) (c : V → γ) : Prop := ∀ e ∈ E, c (L e) ≠ c (R e)
def bad (E : Finset ι) (c : V → γ) : Finset ι := E.filter (fun e ↦ c (L e) = c (R e))

theorem mem_bad {E : Finset ι} {c : V → γ} {e : ι} :
    e ∈ bad L R E c ↔ e ∈ E ∧ c (L e) = c (R e) := mem_filter

theorem good_sub {E F : Finset ι} {c : V → γ} (h : Good L R E c) (hF : F ⊆ E) :
    Good L R F c := fun e he ↦ h e (hF he)

theorem not_good {E : Finset ι} {c : V → γ} (h : ¬ Good L R E c) :
    ∃ e ∈ E, c (L e) = c (R e) := by simpa [Good] using h

def Link (E : Finset ι) (x y : V) : Prop :=
  ∃ e ∈ E, (x = L e ∧ y = R e) ∨ (x = R e ∧ y = L e)

theorem link_symm {E : Finset ι} {x y : V} (h : Link L R E x y) : Link L R E y x := by
  obtain ⟨e,he,h⟩ := h
  exact ⟨e,he,by tauto⟩

def Near (E : Finset ι) (S : Finset V) : ℕ → V → Prop
  | 0, v => v ∈ S
  | n+1, v => Near E S n v ∨ ∃ x, Near E S n x ∧ Link L R E x v

theorem near_le {E : Finset ι} {S : Finset V} {n m : ℕ} {v : V}
    (hn : Near L R E S n v) (hm : n ≤ m) : Near L R E S m v := by
  induction hm with
  | refl => exact hn
  | step _ ih => exact Or.inl ih

theorem near_step {E : Finset ι} {S : Finset V} {n : ℕ} {x y : V}
    (h : Near L R E S n x) (ha : Link L R E x y) : Near L R E S (n+1) y :=
  Or.inr ⟨x,h,ha⟩

theorem near_erase {E : Finset ι} {S : Finset V} {n : ℕ} {v : V} (e : ι)
    (h : Near L R E S n v) : Near L R (E.erase e) (insert (L e) (insert (R e) S)) n v := by
  induction n generalizing v with
  | zero => exact mem_insert_of_mem (mem_insert_of_mem h)
  | succ n ih =>
    rcases h with h | ⟨u,hu,d,hd,hd'⟩
    · exact Or.inl (ih h)
    · by_cases hh : d = e
      · subst d
        apply near_le L R (n := 0) _ (Nat.zero_le _)
        rcases hd' with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [Near]
      · exact Or.inr ⟨u,ih hu,d,mem_erase.mpr ⟨hh,hd⟩,hd'⟩

def Covered (E : Finset ι) (S : Finset V) (r : ℕ) : Prop :=
  ∀ e ∈ E, Near L R E S r (L e) ∧ Near L R E S r (R e)

/-- A path from a center forces the label of its endpoint once the centers are labeled. -/
private theorem predicted {E : Finset ι} {S : Finset V} {r : ℕ} {v : V}
    (g : S → Bool) (hr : Near L R E S r v) :
    ∃ (b : Bool) (P : Finset ι), P ⊆ E ∧ P.card ≤ r ∧
      ∀ (c : V → Bool), (∀ z : S, c z = g z) → Good L R P c → c v = b := by
  induction r generalizing v with
  | zero =>
    exact ⟨g ⟨v,hr⟩,∅,empty_subset _, by simp, fun c hc _ ↦ hc ⟨v,hr⟩⟩
  | succ r ih =>
    rcases hr with hr | ⟨x,hx,e,he,hxy⟩
    · obtain ⟨b,P,hP,hcard,hforce⟩ := ih hr
      exact ⟨b,P,hP,by omega,hforce⟩
    · obtain ⟨b,P,hP,hcard,hforce⟩ := ih hx
      refine ⟨!b,insert e P, insert_subset he hP, (card_insert_le _ _).trans (by omega),?_⟩
      intro c hc hg
      have hb := hforce c hc (good_sub L R hg (subset_insert _ _))
      have he' := hg e (mem_insert_self _ _)
      have hne : c v ≠ c x := by rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto
      exact hb ▸ Bool.eq_not_of_ne hne

/-- A bounded certificate for failure of two-colorability in a covered graph. -/
theorem cert0 {E : Finset ι} {S : Finset V} {r s : ℕ}
    (hcov : Covered L R E S r) (hs : S.card ≤ s)
    (hfail : ∀ c : V → Bool, ¬ Good L R E c) :
    ∃ W ⊆ E, W.card ≤ 2^s * (2*r+1) ∧ ∀ c : V → Bool, ¬ Good L R W c := by
  have hall (g : S → Bool) (v : V) : ∃ (b : Bool) (P : Finset ι), P ⊆ E ∧ P.card ≤ r ∧
      (Near L R E S r v → ∀ c : V → Bool, (∀ z : S, c z = g z) → Good L R P c → c v = b) := by
    by_cases hv : Near L R E S r v
    · obtain ⟨b,P,hP,hcard,h⟩ := predicted L R g hv
      exact ⟨b,P,hP,hcard, fun _ ↦ h⟩
    · exact ⟨false,∅,empty_subset _,by simp, fun h ↦ (hv h).elim⟩
  -- For each assignment on the centers, retain one failing edge and both forcing paths.
  choose b P hsub hcard hforce using hall
  have hex (g : S → Bool) := not_good L R (hfail (b g))
  choose e he hmono using hex
  let C (g : S → Bool) := insert (e g) (P g (L (e g)) ∪ P g (R (e g)))
  have bound (g : S → Bool) : (C g).card ≤ 2*r+1 := by
    have h := card_insert_le (e g) (P g (L (e g)) ∪ P g (R (e g)))
    have h' := card_union_le (P g (L (e g))) (P g (R (e g)))
    have := hcard g (L (e g)); have := hcard g (R (e g)); dsimp [C]; omega
  refine ⟨univ.biUnion C,?_,?_,?_⟩
  · intro i hi
    obtain ⟨g,_,hg⟩ := mem_biUnion.mp hi
    exact insert_subset (he g) (union_subset (hsub _ _) (hsub _ _)) hg
  · have h := sum_le_card_nsmul (univ : Finset (S → Bool)) (fun g ↦ (C g).card) (2*r+1) (fun g _ ↦ bound g)
    simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, smul_eq_mul] at h
    exact card_biUnion_le.trans <| h.trans <| Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hs)
  · intro c hc
    let g : S → Bool := fun z ↦ c z
    have hg := good_sub L R hc (subset_biUnion_of_mem C (mem_univ g))
    have he' := hg (e g) (mem_insert_self _ _)
    have hl := hforce g (L (e g)) (hcov _ (he g)).1 c (fun _ ↦ rfl) (good_sub L R hg <|
      (subset_union_left (s₂ := P g (R (e g)))).trans (subset_insert _ _))
    have hr := hforce g (R (e g)) (hcov _ (he g)).2 c (fun _ ↦ rfl) (good_sub L R hg <|
      (subset_union_right (s₁ := P g (L (e g)))).trans (subset_insert _ _))
    exact he' (hl.trans ((hmono g).trans hr.symm))

/-- Certificate size for requiring at least k deletions; r=radius, s=number of centers. -/
def wBound (r : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, s => 2^s * (2*r+1) * (1 + wBound r k (s+2))

theorem certificate {E : Finset ι} {S : Finset V} {r k s : ℕ}
    (hcov : Covered L R E S r) (hs : S.card ≤ s)
    (hbad : ∀ c : V → Bool, k ≤ (bad L R E c).card) :
    ∃ W ⊆ E, W.card ≤ wBound r k s ∧ ∀ c : V → Bool, k ≤ (bad L R W c).card := by
  induction k generalizing E S s with
  | zero => exact ⟨∅,empty_subset _,by simp [wBound],fun _ ↦ Nat.zero_le _⟩
  | succ k ih =>
    have hf (c : V → Bool) : ¬ Good L R E c := by
      intro hc
      have : bad L R E c = ∅ := eq_empty_iff_forall_notMem.mpr <| fun e he ↦
        (hc e (mem_bad L R |>.mp he).1) (mem_bad L R |>.mp he).2
      have := hbad c; simp_all
    obtain ⟨C,hC,hcard,hfail⟩ := cert0 L R hcov hs hf
    -- A labeling fails on some edge of C. Even after removing that edge,
    -- there is a witness for k further failures.
    have hex (e : ι) : ∃ W ⊆ E.erase e, W.card ≤ wBound r k (s+2) ∧
        ∀ c : V → Bool, k ≤ (bad L R W c).card := by
      apply ih (S := insert (L e) (insert (R e) S))
      · intro d hd
        have h := hcov d (mem_of_mem_erase hd)
        exact ⟨near_erase L R e h.1,near_erase L R e h.2⟩
      · have := card_insert_le (R e) S
        have := card_insert_le (L e) (insert (R e) S); omega
      · intro c
        have hsub : bad L R E c ⊆ insert e (bad L R (E.erase e) c) := by
          intro d hd
          obtain ⟨hE,hm⟩ := (mem_bad L R).mp hd
          by_cases h : d = e
          · simp [h]
          · exact mem_insert_of_mem <| (mem_bad L R).mpr ⟨mem_erase.mpr ⟨h,hE⟩,hm⟩
        have := hbad c; have := card_le_card hsub
        have := card_insert_le e (bad L R (E.erase e) c); omega
    choose W hW hbound hWitness using hex
    let P := C ∪ C.biUnion W
    have hi {e : ι} (he : e ∈ C) : W e ⊆ P :=
      (subset_biUnion_of_mem W he).trans subset_union_right
    refine ⟨P, union_subset hC ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
      exact mem_of_mem_erase (hW j hj)
    · have hcard' : (C.biUnion W).card ≤ C.card * wBound r k (s+2) :=
        card_biUnion_le.trans (sum_le_card_nsmul C (fun i ↦ (W i).card) _ (fun i _ ↦ hbound i))
      calc P.card ≤ C.card + (C.biUnion W).card := card_union_le _ _
        _ ≤ C.card * (1+wBound r k (s+2)) := by rw [Nat.mul_add, Nat.mul_one]; omega
        _ ≤ wBound r (k+1) s := Nat.mul_le_mul_right _ hcard
    · intro c
      obtain ⟨e,he,hm⟩ := not_good L R (hfail c)
      have hne : e ∉ bad L R (W e) c := fun h ↦ notMem_erase _ _ (hW e ((mem_bad L R).mp h).1)
      have hins : insert e (bad L R (W e) c) ⊆ bad L R P c := by
        apply insert_subset
        · exact (mem_bad L R).mpr ⟨mem_union_left _ he,hm⟩
        · intro i h
          obtain ⟨hw,hm'⟩ := (mem_bad L R).mp h
          exact (mem_bad L R).mpr ⟨hi he hw,hm'⟩
      have := card_le_card hins; rw [card_insert_of_notMem hne] at this
      have := hWitness e c; omega

end
end Erdos74.Obstruction

/- Two-palette gluing on successively cleaner neighborhoods. -/

namespace Erdos74.Obstruction
noncomputable section
open Classical Finset
variable {ι V : Type*} (L R : ι → V)

def within (E : Finset ι) (S : Finset V) (r : ℕ) : Finset ι :=
  E.filter fun e ↦ Near L R E S r (L e) ∧ Near L R E S r (R e)

theorem near_within {E : Finset ι} {S : Finset V} {r n : ℕ} {v : V}
    (h : Near L R E S n v) (hr : n ≤ r) : Near L R (within L R E S r) S n v := by
  induction n generalizing v with
  | zero => exact h
  | succ n ih =>
    rcases h with hv | ⟨x,hx,e,he,hxy⟩
    · exact Or.inl (ih hv (by omega))
    · have hx' := near_le L R hx (show n ≤ r by omega)
      have hv := near_le L R (near_step L R hx ⟨e,he,hxy⟩) hr
      exact Or.inr ⟨x, ih hx (by omega), e, mem_filter.mpr ⟨he,by rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto⟩,hxy⟩

theorem within_covered (E : Finset ι) (S : Finset V) (r : ℕ) : Covered L R (within L R E S r) S r := by
  intro e he
  have h := (mem_filter.mp he).2
  exact ⟨near_within L R h.1 le_rfl, near_within L R h.2 le_rfl⟩

/-- Distance to a center, truncated at r+1 (including disconnected vertices). -/
def level (E : Finset ι) (S : Finset V) (r : ℕ) (v : V) : ℕ :=
  Nat.find (show ∃ n, Near L R E S n v ∨ n = r+1 from ⟨_,Or.inr rfl⟩)

theorem level_le_of_near {E : Finset ι} {S : Finset V} {r n : ℕ} {v : V}
    (h : Near L R E S n v) : level L R E S r v ≤ n := Nat.find_min' _ (Or.inl h)

theorem near_of_level_le {E : Finset ι} {S : Finset V} {r n : ℕ} {v : V}
    (h : level L R E S r v ≤ n) (hr : n ≤ r) : Near L R E S n v := by
  have hh : Near L R E S (level L R E S r v) v ∨ level L R E S r v = r+1 := Nat.find_spec (p := fun n ↦ Near L R E S n v ∨ n = r+1) ⟨_, Or.inr rfl⟩
  exact hh.elim (fun hp ↦ near_le L R hp h) (by omega)

theorem level_lip {E : Finset ι} {S : Finset V} {r : ℕ} {v w : V}
    (h : Link L R E v w) : level L R E S r w ≤ level L R E S r v + 1 := by
  by_cases hv : level L R E S r v ≤ r
  · exact level_le_of_near L R (near_step L R (near_of_level_le L R le_rfl hv) h)
  · have hh : level L R E S r w ≤ r+1 := Nat.find_min' _ (Or.inr rfl)
    omega

theorem near_lipschitz {K : Finset ι} {U : Finset V} {k : ℕ} {v : V} {p : V → ℕ}
    (hlip : ∀ x y, Link L R K x y → p y ≤ p x + 1) (hv : Near L R K U k v) :
    ∃ u ∈ U, p v ≤ p u + k ∧ p u ≤ p v + k := by
  induction k generalizing v with
  | zero => exact ⟨v,hv,by omega,by omega⟩
  | succ k ih =>
    rcases hv with hv | ⟨x,hx,ha⟩
    · obtain ⟨u, hu, h₁, h₂⟩ := ih hv; exact ⟨u, hu, by omega, by omega⟩
    · obtain ⟨u, hu, h₁, h₂⟩ := ih hx
      have := hlip _ _ ha; have := hlip _ _ (link_symm L R ha)
      exact ⟨u, hu, by omega, by omega⟩

/-- Among this many layers one misses every forbidden radius-a interval. -/
theorem gap (T : Finset ℕ) (a : ℕ) :
    ∃ j ≤ T.card*(2*a+1), ∀ m ∈ T, j+a < m ∨ m+a < j := by
  let I (m : ℕ) := Icc (m-a) (m+a)
  have hI (m : ℕ) : (I m).card ≤ 2*a+1 := by dsimp [I]; rw [Nat.card_Icc]; omega
  have hb : (T.biUnion I).card ≤ T.card*(2*a+1) :=
    card_biUnion_le.trans (sum_le_card_nsmul T (fun m ↦ (I m).card) _ (fun m _ ↦ hI m))
  have hc : (T.biUnion I).card < (range (T.card*(2*a+1)+1)).card := by simp; omega
  obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨j,by simpa using hj,?_⟩
  intro m hm
  have h : j ∉ I m := fun h ↦ hj' <| mem_biUnion.mpr ⟨m,hm,h⟩
  simp only [I, mem_Icc] at h; omega

def radius : ℕ → ℕ
  | 0 => 0
  | k+1 => 2*k*(2*radius k+1)

def cap (k : ℕ) : ℕ := wBound (radius (k+1)) (k+1) (2*(k+1))

def Local (E : Finset ι) : Prop :=
  ∀ k, ∀ W ⊆ E, W.card ≤ cap k → ∃ c : V → Bool, (bad L R W c).card ≤ k

/-- Four colors, with the first palette on every vertex far from the initial bad edges. -/
theorem four_aux (k : ℕ) (E : Finset ι) (c : V → Bool) (hloc : Local L R E)
    (hc : (bad L R E c).card ≤ k) :
    ∃ d : V → Bool × Bool, Good L R E d ∧
      ∀ v, ¬Near L R E (ends L R (bad L R E c)) (radius k) v → (d v).1 = false := by
  induction k generalizing E c with
  | zero =>
    refine ⟨fun v ↦ (false,c v),?_,fun _ _ ↦ rfl⟩
    intro e he h
    have hm := congrArg Prod.snd h
    have hh : e ∈ bad L R E c := (mem_bad L R).mpr ⟨he,hm⟩
    have := card_pos.mpr ⟨e,hh⟩; omega
  | succ k ih =>
    let S := ends L R (bad L R E c)
    let r := radius (k+1)
    let K := within L R E S r
    have hKE : K ⊆ E := filter_subset _ _
    have hS : S.card ≤ 2*(k+1) := (card_ends L R _).trans (Nat.mul_le_mul_left 2 hc)
    -- On this neighborhood a (k+1)-failure witness would contradict Local.
    have hk : ∃ b : V → Bool, (bad L R K b).card ≤ k := by
      by_contra! h
      obtain ⟨W,hW,hcard,hw⟩ := certificate L R (within_covered L R E S r) hS h
      obtain ⟨b,hb⟩ := hloc k W (hW.trans hKE) hcard
      have := hw b; omega
    obtain ⟨b,hb⟩ := hk
    obtain ⟨d,hd,hd'⟩ := ih K b (fun t W hW ↦ hloc t W (hW.trans hKE)) hb
    let U := ends L R (bad L R K b)
    let p := level L R E S r
    -- Choose a layer far from the new bad endpoints, so its first bit is constant.
    obtain ⟨j,hj,hgap⟩ := gap (U.image p) (radius k)
    have hU : U.card ≤ 2*k := (card_ends L R _).trans (Nat.mul_le_mul_left 2 hb)
    have hjr : j ≤ r := hj.trans <| Nat.mul_le_mul_right _ (card_image_le.trans hU)
    have hbd (v : V) (hv : p v = j) : (d v).1 = false := by
      apply hd'
      intro hn
      have hlip (x y : V) (hxy : Link L R K x y) : p y ≤ p x + 1 := by
        obtain ⟨e,he,hxy⟩ := hxy
        exact level_lip L R ⟨e,hKE he,hxy⟩
      obtain ⟨u,hu,h₁,h₂⟩ := near_lipschitz L R hlip hn
      have := hgap (p u) (mem_image_of_mem p hu); omega
    let flip (z : Bool × Bool) : Bool × Bool := (!z.1,z.2)
    have hflip : Function.Injective flip := by
      rintro ⟨a,b⟩ ⟨x,y⟩ h
      simpa [flip] using h
    -- Swap palettes inside the layer; every crossing edge now joins opposite palettes.
    let d' (v : V) := if p v ≤ j then flip (d v) else (false,c v)
    refine ⟨d',?_,?_⟩
    · intro e he
      have hl : p (L e) ≤ p (R e)+1 := level_lip L R ⟨e,he,Or.inr ⟨rfl,rfl⟩⟩
      have hr : p (R e) ≤ p (L e)+1 := level_lip L R ⟨e,he,Or.inl ⟨rfl,rfl⟩⟩
      by_cases h₁ : p (L e) ≤ j <;> by_cases h₂ : p (R e) ≤ j
      · have heK : e ∈ K := mem_filter.mpr ⟨he,near_of_level_le L R (h₁.trans hjr) le_rfl,
          near_of_level_le L R (h₂.trans hjr) le_rfl⟩
        simpa [d',h₁,h₂,hflip.eq_iff] using hd e heK
      · have hb' := hbd (L e) (by omega)
        simp [d',h₁,h₂,flip,hb']
      · have hb' := hbd (R e) (by omega)
        simp [d',h₁,h₂,flip,hb']
      · have hm : c (L e) ≠ c (R e) := by
          intro hm
          have : Near L R E S 0 (L e) := left_end L R <| (mem_bad L R).mpr ⟨he,hm⟩
          have : p (L e) ≤ 0 := level_le_of_near L R this
          omega
        simp [d',h₁,h₂,hm]
    · intro v hv
      have hn : ¬p v ≤ j := fun h ↦ hv (near_of_level_le L R (h.trans hjr) le_rfl)
      simp [d',hn]

theorem four (E : Finset ι) (hloc : Local L R E) : ∃ d : V → Bool × Bool, Good L R E d := by
  let c : V → Bool := fun _ ↦ false
  obtain ⟨d,hd,_⟩ := four_aux L R _ E c hloc le_rfl
  exact ⟨d,hd⟩

/-- Inverting finite thresholds; monotonicity of cap is not needed. -/
def threshold (k : ℕ) : ℕ := k + 2 * cap k
def slow (n : ℕ) : ℕ := Nat.find (show ∃ k, n ≤ threshold k from ⟨n,by simp [threshold]⟩)

theorem slow_le {n k : ℕ} (hn : n ≤ 2 * cap k) : slow n ≤ k := Nat.find_min' _ (by dsimp [threshold]; omega)

theorem slow_tendsto : Filter.Tendsto slow Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨(∑ i ∈ range b, threshold i) + 1, ?_⟩
  intro n hn
  by_contra! h
  have h' : threshold (slow n) ≤ ∑ i ∈ range b, threshold i := single_le_sum (f := threshold) (by simp) (mem_range.mpr h)
  have hf : n ≤ threshold (slow n) := Nat.find_spec (p := fun k ↦ n ≤ threshold k) ⟨n,by simp [threshold]⟩
  omega

end
end Erdos74.Obstruction
