import FormalConjecturesUtil

/-!
# A four-color obstruction from small cuts

We work with a finite set of unordered pairs; `Cut E t` means that after ignoring
at most `t` edges, `E` admits a binary coloring. In a region dominated by a bounded
number of centers at bounded radius, failure of `Cut E t` has a bounded-size witness
(`core`). Thus bounds on small subgraphs imply bounds on whole neighborhoods
(`neighborhood_cut`), irrespective of their number of vertices.

With these neighborhood bounds, `repair` repeatedly recolors a neighborhood
using two colors disjoint from the two previously used there. This decreases the
number of exceptional edges and ultimately gives a proper four-coloring.
-/

namespace E74Finite

open Finset
variable {V : Type*} [DecidableEq V]
abbrev Edges (V : Type*) := Finset (Sym2 V)

noncomputable section

def ends (E : Edges V) : Finset V := E.biUnion Sym2.toFinset

lemma ends_bound (E : Edges V) : (ends E).card ≤ 2 * E.card := by
  rw [Nat.mul_comm]
  exact Finset.card_biUnion_le_card_mul _ _ _ fun e _ ↦ by
    rw [Sym2.card_toFinset]; split <;> decide

lemma fst_mem_ends {E : Edges V} {v w : V} (h : s(v,w) ∈ E) : v ∈ ends E :=
  Finset.mem_biUnion.mpr ⟨_, h, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..)⟩

lemma snd_mem_ends {E : Edges V} {v w : V} (h : s(v,w) ∈ E) : w ∈ ends E :=
  Finset.mem_biUnion.mpr ⟨_, h, Sym2.mem_toFinset.mpr (Sym2.mem_mk_right ..)⟩

lemma ends_mono {E F : Edges V} (h : E ⊆ F) : ends E ⊆ ends F := by
  rintro v hv
  obtain ⟨e,he,hm⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨e,h he,hm⟩

open Classical in
def nbr (E : Edges V) (S : Finset V) : Finset V :=
  S ∪ (ends E).filter (fun v ↦ ∃ w ∈ S, s(v,w) ∈ E)

lemma mem_nbr {E : Edges V} {S : Finset V} {v : V} :
    v ∈ nbr E S ↔ v ∈ S ∨ ∃ w ∈ S, s(v,w) ∈ E := by
  simp only [nbr, mem_union, mem_filter]
  exact or_congr_right (and_iff_right_of_imp fun ⟨_,_,he⟩ ↦ fst_mem_ends he)

lemma nbr_mono {E F : Edges V} {S T : Finset V} (h : E ⊆ F) (ht : S ⊆ T) :
    nbr E S ⊆ nbr F T := by
  intro v hv
  obtain hs | ⟨w,hw,he⟩ := mem_nbr.mp hv
  · exact mem_nbr.mpr (Or.inl (ht hs))
  · exact mem_nbr.mpr (Or.inr ⟨w,ht hw,h he⟩)

def ball (E : Edges V) (S : Finset V) : ℕ → Finset V
  | 0 => S
  | r+1 => nbr E (ball E S r)

lemma ball_step (E : Edges V) (S : Finset V) (r : ℕ) : ball E S r ⊆ ball E S (r+1) :=
  fun _ hv ↦ mem_nbr.mpr (Or.inl hv)

lemma ball_mono_rad {E : Edges V} {S : Finset V} {r k : ℕ} (h : r ≤ k) :
    ball E S r ⊆ ball E S k := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step h ih => exact ih.trans (ball_step ..)

lemma subset_ball (E : Edges V) (S : Finset V) (r : ℕ) : S ⊆ ball E S r :=
  @ball_mono_rad V _ E S 0 r (Nat.zero_le _)

lemma ball_mono {E F : Edges V} {S T : Finset V} (h : E ⊆ F) (ht : S ⊆ T) (r : ℕ) :
    ball E S r ⊆ ball F T r := by
  induction r with
  | zero => exact ht
  | succ _ ih => exact nbr_mono h ih

lemma ball_add (E : Edges V) (S : Finset V) (a b : ℕ) :
    ball E S (a+b) = ball E (ball E S a) b := by
  induction b with
  | zero => rfl
  | succ b ih => change nbr E (ball E S (a+b)) = nbr E (ball E (ball E S a) b); rw [ih]

def on (E : Edges V) (T : Finset V) : Edges V := E.filter (fun e ↦ e.toFinset ⊆ T)

lemma mem_on {E : Edges V} {T : Finset V} {u v : V} :
    s(u,v) ∈ on E T ↔ s(u,v) ∈ E ∧ u ∈ T ∧ v ∈ T := by simp [on, Sym2.toFinset_mk_eq, Finset.insert_subset_iff]

lemma ends_on (E : Edges V) (T : Finset V) : ends (on E T) ⊆ T := by
  intro v hv
  obtain ⟨e, he, hv'⟩ := mem_biUnion.mp hv
  exact (mem_filter.mp he).2 hv'

lemma ball_on (E : Edges V) (S : Finset V) {r R : ℕ} (h : r ≤ R) :
    ball E S r ⊆ ball (on E (ball E S R)) S r := by
  induction r with
  | zero => exact Subset.rfl
  | succ r ih =>
    intro v hv
    obtain hv' | ⟨w,hw,he⟩ := mem_nbr.mp hv
    · exact mem_nbr.mpr (Or.inl (ih (by omega) hv'))
    · exact mem_nbr.mpr (.inr ⟨w, ih (by omega) hw, mem_on.mpr
        ⟨he, ball_mono_rad h hv, ball_mono_rad (by omega : r ≤ R) hw⟩⟩)

lemma ball_after_del (E D : Edges V) (S : Finset V) (r : ℕ) :
    ball E S r ⊆ ball (E \ D) (S ∪ ends D) r := by
  induction r with
  | zero => exact Finset.subset_union_left
  | succ r ih =>
    intro v hv
    obtain hv' | ⟨w,hw,he⟩ := mem_nbr.mp hv
    · exact mem_nbr.mpr (Or.inl (ih hv'))
    · by_cases h : s(v,w) ∈ D
      · exact subset_ball _ _ _ (mem_union_right _ (fst_mem_ends h))
      · exact mem_nbr.mpr (.inr ⟨w, ih hw, mem_sdiff.mpr ⟨he,h⟩⟩)

def Good {α : Type*} (E : Edges V) (c : V → α) := ∀ u v, s(u,v) ∈ E → c u ≠ c v

def Cut (E : Edges V) (t : ℕ) :=
  ∃ (c : V → Bool) (D : Edges V), D.card ≤ t ∧ Good (E \ D) c

omit [DecidableEq V] in
lemma Good.mono {α : Type*} {E F : Edges V} {c : V → α} (hc : Good E c) (h : F ⊆ E) : Good F c :=
  fun u v hv ↦ hc u v (h hv)

/-- A path to a center determines the binary color of its endpoint from the center color. -/
lemma trace {E : Edges V} {S : Finset V} {r : ℕ} {v : V} (h : v ∈ ball E S r) :
    ∃ (a : S) (path : Edges V) (f : Bool → Bool), path ⊆ E ∧ path.card ≤ r ∧
      ∀ c : V → Bool, Good path c → c v = f (c a) := by
  induction r generalizing v with
  | zero => exact ⟨⟨v,h⟩, ∅, id, empty_subset _, le_rfl, fun _ _ ↦ rfl⟩
  | succ r ih =>
    obtain hv | ⟨w,hw,he⟩ := mem_nbr.mp h
    · obtain ⟨a,P,f,hs,hk,hh⟩ := ih hv
      exact ⟨a,P,f,hs,by omega,hh⟩
    · obtain ⟨a,P,f,hs,hk,hh⟩ := ih hw
      refine ⟨a, insert s(v,w) P, fun b ↦ !(f b), Finset.insert_subset he hs, ?_, ?_⟩
      · exact (Finset.card_insert_le ..).trans (by omega)
      · intro c hc
        change c v = !(f (c a)); rw [← hh c (hc.mono (Finset.subset_insert ..))]
        have hne := hc v w (mem_insert_self ..)
        cases h1 : c v <;> cases h2 : c w <;> simp_all


def firstBound (R p : ℕ) := 2^p * (2*R+1)

/-- For each assignment of center colors, record a clashing predicted edge and the
two paths forcing its endpoint colors. Their union has no proper binary coloring. -/
lemma core0 (E : Edges V) (S : Finset V) {R p : ℕ} (hs : S.card ≤ p)
    (dom : ends E ⊆ ball E S R) (h : ¬ ∃ c : V → Bool, Good E c) :
    ∃ W : Edges V, W ⊆ E ∧ W.card ≤ firstBound R p ∧ ¬ ∃ c : V → Bool, Good W c := by
  choose a path funs hpath hcard pred using fun v : ends E ↦ trace (dom v.2)
  let kcol (g : S → Bool) (v : V) : Bool := if hv : v ∈ ends E then
    funs ⟨v,hv⟩ (g (a ⟨v,hv⟩)) else false
  have clash (g : S → Bool) : ∃ (u v : ends E), s(u.1,v.1) ∈ E ∧ kcol g u = kcol g v := by
    have hn : ¬ Good E (kcol g) := fun hc ↦ h ⟨_,hc⟩
    simp only [Good, not_forall, not_not] at hn
    obtain ⟨u,v,he,hc⟩ := hn
    exact ⟨⟨u, fst_mem_ends he⟩, ⟨v, snd_mem_ends he⟩, he, hc⟩
  choose u v edge eq using clash
  let P (i : S → Bool) : Edges V := insert s((u i).1,(v i).1) (path (u i) ∪ path (v i))
  have PS (i) : P i ⊆ E := Finset.insert_subset (edge i) (Finset.union_subset (hpath _) (hpath _))
  have PC (i) : (P i).card ≤ 2*R+1 := by
    exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_union_le ..).trans (by
      have := hcard (u i); have := hcard (v i); omega)))
  let W := Finset.univ.biUnion P
  refine ⟨W, ?_, ?_, ?_⟩
  · intro e he; obtain ⟨i,_,hp⟩ := mem_biUnion.mp he; exact PS i hp
  · change (univ.biUnion P).card ≤ _
    calc _ ≤ (univ : Finset (S → Bool)).card * (2*R+1) :=
            Finset.card_biUnion_le_card_mul _ _ _ (fun i _ ↦ PC i)
         _ ≤ firstBound R p := by simp only [card_univ, Fintype.card_fun, Fintype.card_bool,
                                   Fintype.card_coe, firstBound]; gcongr; omega
  · rintro ⟨c, hc⟩
    let g : S → Bool := fun x ↦ c x.1
    have hw : ∀ i, P i ⊆ W := fun i _ he ↦ mem_biUnion.mpr ⟨i,mem_univ i,he⟩
    have hh := hc.mono (hw g)
    have hu := pred (u g) c (hh.mono ((Finset.subset_union_left).trans (subset_insert ..)))
    have hv := pred (v g) c (hh.mono ((Finset.subset_union_right).trans (subset_insert ..)))
    have heq := eq g
    simp only [kcol, dif_pos (u g).2, dif_pos (v g).2, g] at heq
    exact hh _ _ (mem_insert_self ..) (hu.trans (heq.trans hv.symm))


def coreBound (R : ℕ) : ℕ → ℕ → ℕ
  | 0, p => firstBound R p
  | t+1, p => firstBound R p + firstBound R p * coreBound R t (p+2)

/-- A bounded witness to failure of `Cut` inside a region of bounded radius.
Any successful deletion would have to hit the nonbipartite core of `core0`. For
each edge it could hit, include a witness from the graph omitting that edge. -/
lemma core (E : Edges V) (S : Finset V) {R p t : ℕ} (hs : S.card ≤ p)
    (dom : ends E ⊆ ball E S R) (h : ¬ Cut E t) :
    ∃ W : Edges V, W ⊆ E ∧ W.card ≤ coreBound R t p ∧ ¬ Cut W t := by
  induction t generalizing p S E with
  | zero =>
    have hn : ¬ ∃ c : V → Bool, Good E c := by
      rintro ⟨c,hh⟩; exact h ⟨c, ∅, by simp, by simpa using hh⟩
    obtain ⟨W,ss,cc,hnh⟩ := core0 E S hs dom hn
    refine ⟨W, ss, cc, ?_⟩
    rintro ⟨c, D, hD, hc⟩
    have he : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hD)
    exact hnh ⟨c, by simpa [he] using hc⟩
  | succ t ih =>
    have hn : ¬ ∃ c : V → Bool, Good E c := by
      rintro ⟨c,hh⟩; exact h ⟨c, ∅, by simp, by simpa using hh⟩
    obtain ⟨P,hP,pb,nP⟩ := core0 E S hs dom hn
    have child (e : P) : ∃ W : Edges V, W ⊆ E \ {e.1} ∧ W.card ≤ coreBound R t (p+2) ∧ ¬ Cut W t := by
      apply ih _ (S ∪ ends {e.1})
      · have h2 := ends_bound ({e.1} : Edges V); simp only [card_singleton, mul_one] at h2
        exact (card_union_le ..).trans (by omega)
      · exact (ends_mono Finset.sdiff_subset).trans (dom.trans (ball_after_del E {e.1} S R))
      · rintro ⟨c,D,hD,hc⟩
        apply h; refine ⟨c, insert e.1 D, (card_insert_le ..).trans (by omega), ?_⟩
        intro u v he
        have ⟨h1,h2⟩ := mem_sdiff.mp he
        exact hc _ _ (by simpa [mem_sdiff, mem_insert, not_or, and_assoc] using And.intro h1 h2)
    choose W sw cw nw using child
    let WW := P ∪ P.attach.biUnion W
    refine ⟨WW, ?_, ?_, ?_⟩
    · apply Finset.union_subset hP
      intro x hx; obtain ⟨e,_,hx'⟩ := mem_biUnion.mp hx
      exact mem_sdiff.mp (sw e hx') |>.1
    · calc WW.card ≤ P.card + (P.attach.biUnion W).card := card_union_le ..
           _ ≤ firstBound R p + P.attach.card * coreBound R t (p+2) :=
              Nat.add_le_add pb (card_biUnion_le_card_mul _ _ _ fun e _ ↦ cw e)
           _ ≤ coreBound R (t+1) p := by simp only [coreBound, card_attach]; gcongr
    · rintro ⟨c,D,hD,hc⟩
      obtain ⟨e,he⟩ : ∃ e : P, e.1 ∈ D := by
        by_contra! hh
        exact nP ⟨c, fun u v huv ↦ hc u v (mem_sdiff.mpr
          ⟨mem_union_left _ huv, hh ⟨_,huv⟩⟩)⟩
      apply nw e
      refine ⟨c, D.erase e.1, by rw [Finset.card_erase_of_mem he]; omega, ?_⟩
      intro u v huv
      have ⟨h1,h2⟩ := mem_sdiff.mp huv
      have hne := (mem_sdiff.mp (sw e h1)).2
      exact hc u v (mem_sdiff.mpr
        ⟨mem_union_right _ (mem_biUnion.mpr ⟨e, mem_attach .., h1⟩),
         fun hD' ↦ h2 (mem_erase.mpr ⟨by simpa using hne, hD'⟩)⟩)


def rad : ℕ → ℕ
  | 0 => 0
  | t+1 => (2*t+1)*(rad t + 1)

def budget (t : ℕ) := 2 * coreBound (rad (t+1)) t (2*(t+1))

def SmallCuts (E : Edges V) := ∀ (t : ℕ) (W : Edges V), W ⊆ E → (ends W).card ≤ budget t → Cut W t

/-- The small-subgraph bounds give a good cut on an entire neighborhood, by `core`. -/
lemma neighborhood_cut (E : Edges V) (h : SmallCuts E) (t : ℕ) (S : Finset V)
    (hs : S.card ≤ 2*(t+1)) : Cut (on E (ball E S (rad (t+1)))) t := by
  let U := ball E S (rad (t+1))
  by_contra hn
  have dom : ends (on E U) ⊆ ball (on E U) S (rad (t+1)) :=
    (ends_on E U).trans (ball_on E S le_rfl)
  obtain ⟨W, hW, hw, hh⟩ := core (on E U) S hs dom hn
  exact hh (h t W (hW.trans (filter_subset ..))
    ((ends_bound _).trans (Nat.mul_le_mul_left 2 hw)))

/-- Among `m` successive annuli, one misses a given set of fewer than `m` vertices. -/
lemma band {X : ℕ → Finset V} (mono : Monotone X) (D : Finset V) {m : ℕ} (h : D.card < m) :
    ∃ i < m, ∀ v ∈ D, v ∈ X (i+1) → v ∈ X i := by
  by_contra! hn
  choose x hx hxnext hxnot using fun i : Fin m ↦ hn i i.isLt
  let g (i : Fin m) : D := ⟨x i, hx i⟩
  have hneq {i j : Fin m} (hlt : i < j) : g i ≠ g j := by
    intro e
    have hmem := mono (by exact hlt : i.val + 1 ≤ j.val) (hxnext i)
    apply hxnot j
    have he : x i = x j := congrArg Subtype.val e
    rw [← he]; exact hmem
  have hinj : Function.Injective g := by
    intro i j he
    rcases lt_trichotomy i j with hij | heq | hji
    · exact (hneq hij he).elim
    · exact heq
    · exact (hneq hji he.symm).elim
  have hcard := Fintype.card_le_of_injective g hinj
  simp only [Fintype.card_fin,Fintype.card_coe] at hcard
  omega

/-- Repair a coloring proper off at most `t` edges. The first bit selects one of
two disjoint pairs of colors; near the exceptional edges only one pair is in use.
Change to the other pair inside a ball, with its boundary chosen in a band free of
new exceptional endpoints. This preserves the invariant for the recursive call. -/
lemma repair (E : Edges V) (H : SmallCuts E) (t : ℕ) (D : Edges V)
    (c : V → Bool × Bool) (p : Bool) (hs : D.card ≤ t) (hc : Good (E \ D) c)
    (hp : ∀ v ∈ ball E (ends D) (rad t + 1), (c v).1 = p) :
    ∃ c' : V → Bool × Bool, Good E c' := by
  induction t generalizing D c p with
  | zero =>
    have he : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    exact ⟨c,by simpa [he] using hc⟩
  | succ t ih =>
    let S := ends D
    let w := rad t + 1
    have hS : S.card ≤ 2*(t+1) := (ends_bound _).trans (Nat.mul_le_mul_left _ hs)
    obtain ⟨b,F,hF,hb⟩ := neighborhood_cut E H t S hS
    let X (i : ℕ) := ball E S (i*w)
    have hX : Monotone X := fun _ _ hij ↦ ball_mono_rad (Nat.mul_le_mul_right _ hij)
    obtain ⟨i,hi,empty⟩ := band hX (ends F) (m := 2*t+1)
      (lt_of_le_of_lt ((ends_bound _).trans (Nat.mul_le_mul_left _ hF)) (Nat.lt_succ_self _))
    let r := (i+1)*w
    let U := X (i+1)
    have hr : r ≤ rad (t+1) := Nat.mul_le_mul_right _ hi
    have hU : U ⊆ ball E S (rad (t+1)) := ball_mono_rad hr
    have hUV {u v : V} (hu : u ∈ U) (he : s(v,u) ∈ E) : (c v).1 = p := by
      apply hp
      apply ball_mono_rad (Nat.succ_le_succ hr)
      exact mem_nbr.mpr (.inr ⟨u,hu,he⟩)
    let c' (v : V) : Bool × Bool := if v ∈ U then (!p,b v) else c v
    let F' := on F U
    have hgood : Good (E \ F') c' := by
      intro u v he
      obtain ⟨hE,hF'⟩ := Finset.mem_sdiff.mp he
      by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
      · have hne : b u ≠ b v := hb u v (Finset.mem_sdiff.mpr
          ⟨mem_on.mpr ⟨hE,hU hu,hU hv⟩, fun h ↦ hF' (mem_on.mpr ⟨h,hu,hv⟩)⟩)
        simpa [c',hu,hv] using hne
      · intro heq
        have hva := hUV hu (by rwa [Sym2.eq_swap] : s(v,u) ∈ E)
        have he' := congrArg Prod.fst heq
        simp [c',hu,hv,hva] at he'
      · intro heq
        have hua := hUV hv hE
        have he' := congrArg Prod.fst heq
        simp [c',hu,hv,hua] at he'
      · have nhd : s(u,v) ∉ D := fun he ↦ hu (subset_ball E S r (fst_mem_ends he))
        simpa [c',hu,hv] using hc u v (Finset.mem_sdiff.mpr ⟨hE,nhd⟩)
    have centers : ends F' ⊆ X i := fun v hv ↦ empty v (ends_mono (filter_subset ..) hv)
                                                     (ends_on F U hv)
    have margin : ball E (ends F') (rad t+1) ⊆ U := by
      calc ball E (ends F') (rad t+1) ⊆ ball E (X i) w := ball_mono Subset.rfl centers _
           _ = ball E S (i*w+w) := (ball_add E S _ _).symm
           _ = U := by change ball E S (i*w+w) = ball E S ((i+1)*w); rw [Nat.succ_mul]
    exact ih F' c' (!p) ((card_le_card (filter_subset ..)).trans hF) hgood
      (fun v hv ↦ by simp [c',margin hv])

lemma four_of_smallCuts (E : Edges V) (H : SmallCuts E) : ∃ c : V → Bool × Bool, Good E c :=
  repair E H E.card E (fun _ ↦ (false,false)) false le_rfl
    (fun _ _ he ↦ False.elim (by simp at he)) (fun _ _ ↦ rfl)

end
end E74Finite
