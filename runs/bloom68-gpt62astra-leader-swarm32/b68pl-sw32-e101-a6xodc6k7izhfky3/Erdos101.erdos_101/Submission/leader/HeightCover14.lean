import Mathlib

/-!
# Bounded coefficient covering for dense four-element circuits

A partial capture for triples is applied only to fresh labels.  This avoids cumulative height
inflation: after the partial-capture rounds, at most two coefficient promotions are needed.
The height arithmetic works for any nonnegative log-height with the usual subadditive estimates.
-/

namespace Erdos101.HeightCover14
open Finset
open scoped BigOperators
noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- A linear 4-uniform hypergraph: two labels determine at most one edge. -/
structure Web (ι : Type*) [DecidableEq ι] where
  sites : Finset ι
  edges : Finset (Finset ι)
  supported : ∀ e ∈ edges, e ⊆ sites
  four : ∀ e ∈ edges, e.card = 4
  unique : ∀ {e} (_ : e ∈ edges) {f} (_ : f ∈ edges) {x y : ι}, x ≠ y →
    x ∈ e → y ∈ e → x ∈ f → y ∈ f → e = f

namespace Web
variable (G : Web ι)

def star (x : ι) := G.edges.filter fun e => x ∈ e

/-- Edges containing a vertex whose other three vertices are already in `W`. -/
def clean (W : Finset ι) (x : ι) := (G.star x).filter fun e => e.erase x ⊆ W

/-- Charge the non-clean edges through `x` injectively to missing other vertices. -/
lemma star_le_clean_add (W : Finset ι) (x : ι) :
    (G.star x).card ≤ (G.clean W x).card + (G.sites \ W).card := by
  classical
  let B := G.star x \ G.clean W x
  have hex {e} (he : e ∈ B) : ∃ y, y ∈ e ∧ y ≠ x ∧ y ∉ W := by
    obtain ⟨hs,hc⟩ := mem_sdiff.mp he
    have hn : ¬ e.erase x ⊆ W := fun h => hc (mem_filter.mpr ⟨hs,h⟩)
    obtain ⟨y,hy,hy'⟩ := not_subset.mp hn
    exact ⟨y,(mem_erase.mp hy).2,(mem_erase.mp hy).1,hy'⟩
  let p := fun e => if h : e ∈ B then (hex h).choose else x
  have hp {e} (he : e∈B) : p e ∈ e ∧ p e ≠ x ∧ p e ∉ W := by
    simpa only [p,dif_pos he] using (hex he).choose_spec
  have hb : B.card ≤ (G.sites\W).card := by
    apply card_le_card_of_injOn p
    · intro e he
      exact mem_sdiff.mpr ⟨G.supported _ (mem_filter.mp (mem_sdiff.mp he).1).1 (hp he).1,
        (hp he).2.2⟩
    · intro e he f hf h
      obtain ⟨he',hx₁⟩ := mem_filter.mp (mem_sdiff.mp he).1
      obtain ⟨hf',hx₂⟩ := mem_filter.mp (mem_sdiff.mp hf).1
      exact G.unique he' hf' (hp he).2.1 (hp he).1 hx₁ (h ▸ (hp hf).1) hx₂
  have hC : G.clean W x ⊆ G.star x := filter_subset ..
  have h := card_sdiff_of_subset hC
  have h' := card_le_card hC
  dsimp only [B] at hb
  omega

/-- Edges not already determined from two members of `U`. -/
def thin (U : Finset ι) := G.edges.filter fun e => (e ∩ U).card ≤ 1

lemma residual_triples (U : Finset ι) : ∃ T : Finset (Finset ι),
    T.card = (G.thin U).card ∧
    ∀ t ∈ T, t.card = 3 ∧ t ⊆ G.sites \ U ∧ ∃ e ∈ G.edges, t ⊆ e := by
  classical
  have hex {e} (he : e ∈ G.thin U) : ∃ t ⊆ e \ U, t.card = 3 := by
    apply exists_subset_card_eq
    have h := card_inter_add_card_sdiff e U
    rw [G.four _ (mem_filter.mp he).1] at h
    have hm := (mem_filter.mp he).2
    omega
  let choice := fun e => if h : e ∈ G.thin U then (hex h).choose else ∅
  have hch {e} (he : e ∈ G.thin U) : choice e ⊆ e\U ∧ (choice e).card = 3 := by
    simpa only [choice,dif_pos he] using (hex he).choose_spec
  refine ⟨(G.thin U).image choice,card_image_of_injOn ?_,?_⟩
  · intro e he f hf eq
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < (choice e).card by rw [(hch he).2]; decide)
    exact G.unique (mem_filter.mp he).1 (mem_filter.mp hf).1 hxy
      (mem_sdiff.mp ((hch he).1 hx)).1 (mem_sdiff.mp ((hch he).1 hy)).1
      (mem_sdiff.mp ((hch hf).1 (eq ▸ hx))).1 (mem_sdiff.mp ((hch hf).1 (eq ▸ hy))).1
  · intro t ht
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    refine ⟨(hch he).2,?_,e,(mem_filter.mp he).1,(hch he).1.trans sdiff_subset⟩
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp ((hch he).1 hx)
    exact mem_sdiff.mpr ⟨G.supported _ (mem_filter.mp he).1 hx,hx'⟩

/-- If few edges are thin, the complement of the union of all thick edges has fewer
vertices than the degree of any vertex in a `1/K`-minimum-degree web. -/
lemma sparse_residual (K : ℕ) (U : Finset ι)
    (hdeg : ∀ x ∈ G.sites, G.sites.card ≤ K * (G.star x).card)
    (hsmall : 4 * K^2 * (G.thin U).card < G.sites.card^2) :
    let W := (G.edges \ G.thin U).biUnion id
    ∀ x ∈ G.sites, (G.sites \ W).card < (G.star x).card := by
  classical
  dsimp only
  let W := (G.edges \ G.thin U).biUnion id
  let X := G.sites \ W
  have hstar {x} (hx : x∈X) : G.star x = (G.thin U).filter fun e => x∈e := by
    ext e
    constructor
    · intro he
      obtain ⟨he',hxe⟩ := mem_filter.mp he
      refine mem_filter.mpr ⟨?_,hxe⟩
      by_contra hn
      exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨e,mem_sdiff.mpr ⟨he',hn⟩,hxe⟩)
    · intro he
      obtain ⟨hm,hxe⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨(mem_filter.mp hm).1,hxe⟩
  have hsum : ∑ x∈X, (G.star x).card ≤ (G.thin U).card*4 := by
    calc
      _ = ∑ x∈X, ((G.thin U).filter fun e => x∈e).card := sum_congr rfl fun x hx => by rw [hstar hx]
      _ = ∑ e∈G.thin U, (X.filter fun x => x∈e).card := by simp only [card_filter]; exact sum_comm
      _ ≤ ∑ _e∈G.thin U, 4 := sum_le_sum fun e he => by
        rw [← G.four _ (mem_filter.mp he).1]
        exact card_le_card fun x hx => (mem_filter.mp hx).2
      _ = _ := by simp
  have hsc : X.card*G.sites.card ≤ K*((G.thin U).card*4) := by
    have h := sum_le_sum (s:=X) (fun x hx => hdeg x (mem_sdiff.mp hx).1)
    simp only [sum_const,Nat.nsmul_eq_mul,←mul_sum] at h
    exact h.trans (Nat.mul_le_mul_left _ hsum)
  have hsc' : G.sites.card * (K*X.card) < G.sites.card * G.sites.card := by
    calc
      _ = K * (X.card * G.sites.card) := by ring
      _ ≤ K * (K * ((G.thin U).card*4)) := Nat.mul_le_mul_left _ hsc
      _ = 4*K^2*(G.thin U).card := by ring
      _ < _ := by simpa only [sq] using hsmall
  intro x hx
  exact Nat.lt_of_mul_lt_mul_left ((Nat.lt_of_mul_lt_mul_left hsc').trans_le (hdeg x hx))
end Web

variable {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]

/-- Exact coordinate expansion over a fixed anchor list, with height measured on its coefficients. -/
def Rep (H : F → ℝ) (P : ι → V) (J : Finset ι) (s : ℝ) (x : ι) : Prop :=
  ∃ c : ι → F, (∀ j ∈ J, H (c j) ≤ s) ∧ P x = ∑ j ∈ J, c j • P j

lemma Rep.enlarge {H : F → ℝ} {P : ι → V} {J A : Finset ι} {s : ℝ} {x : ι}
    (h : Rep H P J s x) (hj : J ⊆ A) (hz : H 0 ≤ s) : Rep H P A s x := by
  classical
  obtain ⟨c,hc,he⟩ := h
  let d := fun j => if j∈J then c j else 0
  refine ⟨d,fun j _ => ?_,?_⟩
  · by_cases hj' : j∈J
    · simpa only [d,if_pos hj'] using hc j hj'
    · simpa only [d,if_neg hj'] using hz
  · rw [he,←sum_subset hj (f:=fun j => d j • P j) (by intro j _ hn; simp [d,hn])]
    exact sum_congr rfl fun j h => by simp [d,h]

omit [DecidableEq ι] in
lemma Rep.mono {H : F → ℝ} {P : ι → V} {J : Finset ι} {s t : ℝ} {x : ι}
    (h : Rep H P J s x) (hst : s ≤ t) : Rep H P J t x := by
  obtain ⟨c,hc,he⟩ := h
  exact ⟨c,fun i hi => (hc i hi).trans hst,he⟩

omit [DecidableEq ι] in
/-- Recovering a third vertex from two known vertices inflates the coefficient height only once. -/
lemma Rep.pair {H : F → ℝ} {P : ι → V} {J : Finset ι} {s L C : ℝ} {x y z : ι} {a b : F}
    (hadd : ∀ v w, H (v+w) ≤ H v + H w + C) (hmul : ∀ v w, H (v*w) ≤ H v+H w)
    (hx : Rep H P J s x) (hy : Rep H P J s y) (ha : H a ≤ L) (hb : H b ≤ L)
    (he : P z = a • P x + b • P y) : Rep H P J (2*(L+s)+C) z := by
  obtain ⟨f,hf,ef⟩ := hx
  obtain ⟨g,hg,eg⟩ := hy
  refine ⟨fun j => a*f j + b*g j, ?_, ?_⟩
  · intro j hj
    linarith [hadd (a*f j) (b*g j),hmul a (f j),hmul b (g j),hf j hj,hg j hj]
  · simp only [he,ef,eg,Finset.smul_sum,smul_smul,add_smul,sum_add_distrib]

/-- Small exact two-partner expressions are needed on every good edge.  Values at an edge's
original two vertices are included here; they use `1` and `0`. -/
def EdgeCoeffs (G : Web ι) (H : F → ℝ) (P : ι → V) (L : ℝ) : Prop :=
  ∀ e ∈ G.edges, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → ∀ z ∈ e,
    ∃ a b : F, H a ≤ L ∧ H b ≤ L ∧ P z = a • P x + b • P y

/-- Two last promotions when the residual triple family is small. -/
theorem finish {G : Web ι} {H : F → ℝ} {P : ι → V} {K : ℕ} {L s C : ℝ}
    {U J : Finset ι} (hdeg : ∀ x ∈ G.sites, G.sites.card ≤ K * (G.star x).card)
    (hsmall : 4*K^2*(G.thin U).card < G.sites.card^2)
    (he : EdgeCoeffs G H P L) (hU : ∀ x ∈ U, Rep H P J s x)
    (hadd : ∀ v w, H (v+w) ≤ H v+H w+C) (hmul : ∀ v w, H (v*w) ≤ H v+H w) :
    ∀ x∈G.sites, Rep H P J (4*s+6*L+3*C) x := by
  classical
  let W := (G.edges \ G.thin U).biUnion id
  have hW {z} (hz : z∈W) : Rep H P J (2*(L+s)+C) z := by
    obtain ⟨e,hef,hze⟩ := mem_biUnion.mp hz
    obtain ⟨he',hn⟩ := mem_sdiff.mp hef
    have h' : 1 < (e∩U).card := lt_of_not_ge fun h => hn (mem_filter.mpr ⟨he',h⟩)
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp h'
    obtain ⟨a,b,ha,hb,ee⟩ := he e he' x (mem_inter.mp hx).1 y (mem_inter.mp hy).1 hxy z hze
    exact (hU _ (mem_inter.mp hx).2).pair hadd hmul (hU _ (mem_inter.mp hy).2) ha hb ee
  intro z hz
  have hl := G.sparse_residual K U hdeg hsmall z hz
  have hs := G.star_le_clean_add W z
  have hn : (G.clean W z).Nonempty := card_pos.mp (by change (G.sites \ W).card < _ at hl; omega)
  obtain ⟨e,hc⟩ := hn
  obtain ⟨hh,hc⟩ := mem_filter.mp hc
  obtain ⟨hed,hze⟩ := mem_filter.mp hh
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < (e.erase z).card by
    rw [card_erase_of_mem hze,G.four e hed]; decide)
  obtain ⟨a,b,ha,hb,ee⟩ := he e hed x (mem_erase.mp hx).2 y (mem_erase.mp hy).2 hxy z hze
  exact ((hW (hc hx)).pair hadd hmul (hW (hc hy)) ha hb ee).mono (by linarith)

/-- Partial capture (`capture`) can be provided by the subspace projector/Welch argument.
It is tested on *ordinary triples* of fresh labels lying on original edges.  The conclusion
has an `n`-independent list of anchors and an `n`-independent height cost, and represents
**every** active label, not merely the endpoints in a dense subconfiguration. -/
theorem full_cover (G : Web ι) (H : F → ℝ) (P : ι → V) (K D M : ℕ) (L s C : ℝ)
    (hD : 0 < D) (h0 : H 0 ≤ s) (hL : 0 ≤ L) (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hadd : ∀ v w, H (v+w) ≤ H v+H w+C) (hmul : ∀ v w, H (v*w) ≤ H v+H w)
    (hdeg : ∀ x ∈ G.sites, G.sites.card ≤ K * (G.star x).card)
    (he : EdgeCoeffs G H P L)
    (capture : ∀ R ⊆ G.sites, ∀ T : Finset (Finset ι),
      (∀ t∈T, t.card=3 ∧ t⊆R ∧ ∃ e∈G.edges, t⊆e) → G.sites.card^2 ≤ 4*K^2*T.card →
      ∃ A ⊆ R, A.card ≤ M ∧ ∃ Z ⊆ R, G.sites.card ≤ D*Z.card ∧ ∀ x ∈ Z, Rep H P A s x) :
    ∃ J ⊆ G.sites, J.card ≤ D*M ∧ ∀ x ∈ G.sites, Rep H P J (4*s+6*L+3*C) x := by
  classical
  let Goal := ∃ J ⊆ G.sites, J.card ≤ D*M ∧ ∀ x ∈ G.sites, Rep H P J (4*s+6*L+3*C) x
  have build (k : ℕ) (hk : k ≤ D) : Goal ∨
      ∃ J ⊆ G.sites, J.card ≤ k*M ∧ ∃ U ⊆ G.sites, k*G.sites.card ≤ D*U.card ∧
        ∀ x ∈ U, Rep H P J s x := by
    induction k with
    | zero => right; refine ⟨∅,empty_subset _,by simp,∅,empty_subset _,by simp,?_⟩; simp
    | succ k ih =>
      obtain h | ⟨J,hJ,hcard,U,hU,hprog,hrep⟩ := ih (by omega)
      · exact Or.inl h
      by_cases hd : G.sites.card^2 ≤ 4*K^2*(G.thin U).card
      · obtain ⟨T,hT,hrows⟩ := G.residual_triples U
        obtain ⟨A,hA,hAc,Z,hZ,hZc,hZrep⟩ := capture (G.sites\U) sdiff_subset T hrows (hT ▸ hd)
        right
        refine ⟨J∪A,union_subset hJ (hA.trans sdiff_subset),?_,U∪Z,union_subset hU (hZ.trans sdiff_subset),?_,?_⟩
        · calc
            _ ≤ _ := card_union_le J A
            _ ≤ k*M+M := Nat.add_le_add hcard hAc
            _ = _ := (Nat.succ_mul _ _).symm
        · have hdj : Disjoint U Z := disjoint_left.mpr fun x hx hz => (mem_sdiff.mp (hZ hz)).2 hx
          rw [card_union_of_disjoint hdj,Nat.succ_mul,Nat.mul_add]
          exact Nat.add_le_add hprog hZc
        · intro x hx
          obtain hx | hx := mem_union.mp hx
          · exact (hrep x hx).enlarge subset_union_left h0
          · exact (hZrep x hx).enlarge subset_union_right h0
      · exact Or.inl ⟨J,hJ,hcard.trans (Nat.mul_le_mul_right _ (by omega)),
            finish hdeg (lt_of_not_ge hd) he hrep hadd hmul⟩
  obtain h | ⟨J,hJ,hcard,U,hU,hprog,hrep⟩ := build D le_rfl
  · exact h
  · have hfull := eq_of_subset_of_card_le hU (Nat.le_of_mul_le_mul_left hprog hD)
    subst U
    exact ⟨J,hJ,hcard,fun x hx => (hrep x hx).mono (by linarith)⟩

end
end Erdos101.HeightCover14

namespace Erdos101.HeightCover14
open Finset
noncomputable section

section Recovery
variable {F I : Type*} [Field F]

private def bracket (u v : I → F) (i j : I) := u i * v j - u j * v i

private lemma exists_bracket {u v : I → F} (hu : u ≠ 0) (hv : ∀ a : F, v ≠ a • u) :
    ∃ i j, bracket u v i j ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! hn
    exact hu (funext hn)
  by_contra! hn
  apply hv (v i / u i)
  ext j
  simp only [Pi.smul_apply,smul_eq_mul]
  field_simp [hi]
  dsimp only [bracket] at hn
  linear_combination hn i j

/-- A projective separator of the second secant through three coordinate tests. -/
private def sep (s t : I → F) (i j k : I) (w : I → F) :=
  bracket s t i j * w k - bracket w t i j * s k - bracket s w i j * t k

private lemma sep_lin (s t : I → F) (i j k : I) (u v : I→F) (a b : F) :
    sep s t i j k (a • u + b • v) = a*sep s t i j k u + b*sep s t i j k v := by
  simp only [sep,bracket,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring

private lemma sep_s (s t : I → F) (i j k : I) : sep s t i j k s = 0 := by
  simp only [sep,bracket]; ring

private lemma sep_t (s t : I → F) (i j k : I) : sep s t i j k t = 0 := by
  simp only [sep,bracket]; ring

private lemma bound_sep {H : F → ℝ} {B C : ℝ}
    (hmul : ∀ a b, H (a*b) ≤ H a+H b) (hsub : ∀ a b, H (a-b) ≤ H a+H b+C)
    {s t w : I → F} (hs : ∀ i, H (s i) ≤ B) (ht : ∀ i, H (t i) ≤ B)
    (hw : ∀ i, H (w i) ≤ B) (i j k : I) : H (sep s t i j k w) ≤ 15*B+5*C := by
  have hb (p q : I→F) (hp : ∀ i, H (p i) ≤ B) (hq : ∀ i, H (q i) ≤ B) :
      H (bracket p q i j) ≤ 4*B+C := by
    dsimp only [bracket]
    linarith [hsub (p i*q j) (p j*q i),hmul (p i) (q j),hmul (p j) (q i),hp i,hp j,hq i,hq j]
  generalize he : bracket s t i j = e
  generalize hf : bracket w t i j = f
  generalize hg : bracket s w i j = g
  dsimp only [sep]
  rw [he,hf,hg]
  have hb₁ := hb s t hs ht
  have hb₂ := hb w t hw ht
  have hb₃ := hb s w hs hw
  rw [he] at hb₁; rw [hf] at hb₂; rw [hg] at hb₃
  linarith [hsub (e*w k - f*s k) (g*t k),hsub (e*w k) (f*s k),
    hmul e (w k),hmul f (s k),hmul g (t k),hs k,ht k,hw k]

/-- The projective intersection of two different secants through four known small-coordinate
vectors again admits a small-coordinate representative.  No division-height estimates or
ambient-dimension dependence are needed. -/
theorem intersection_low {H : F → ℝ} {B C : ℝ}
    (hmul : ∀ a b, H (a*b) ≤ H a+H b) (hsub : ∀ a b, H (a-b) ≤ H a+H b+C)
    {s t u v z : I → F} (hs : ∀ i, H (s i) ≤ B) (ht : ∀ i, H (t i) ≤ B)
    (hu : ∀ i, H (u i) ≤ B) (hv : ∀ i, H (v i) ≤ B)
    (hs' : s ≠ 0) (hst : ∀ a : F, t ≠ a • s)
    (hsep : ∀ a b : F, v ≠ a • s + b • t)
    {a b c d : F} (ha : a ≠ 0) (h₁ : z = a • u + b • v) (h₂ : z = c • s + d • t) :
    ∃ r : F, r ≠ 0 ∧ ∀ i, H (r*z i) ≤ 32*B+11*C := by
  obtain ⟨i,j,hd⟩ := exists_bracket hs' hst
  obtain ⟨k,hk⟩ : ∃ k, sep s t i j k v ≠ 0 := by
    by_contra! hn
    apply hsep (bracket v t i j/bracket s t i j) (bracket s v i j/bracket s t i j)
    ext k
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp [hd]
    dsimp only [sep] at hn
    linear_combination hn k
  let ℓ := sep s t i j k
  have hlz : ℓ z = 0 := by
    rw [h₂]; dsimp only [ℓ]; rw [sep_lin,sep_s,sep_t]; ring
  have hab : a*ℓ u+b*ℓ v=0 := by
    rw [h₁] at hlz
    simpa only [ℓ, sep_lin] using hlz
  refine ⟨ℓ v/a,div_ne_zero hk ha,?_⟩
  intro m
  have hm : (ℓ v /a)*z m=ℓ v*u m - ℓ u*v m := by
    rw [h₁]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp [ha]
    linear_combination hab*(v m)
  rw [hm]
  have hb₁ := bound_sep hmul hsub hs ht hu i j k
  have hb₂ := bound_sep hmul hsub hs ht hv i j k
  change H (ℓ u) ≤ _ at hb₁; change H (ℓ v) ≤ _ at hb₂
  linarith [hsub (ℓ v*u m) (ℓ u*v m),hmul (ℓ v) (u m),hmul (ℓ u) (v m),hu m,hv m]

/-- In a faithful projective web, a multi-vertex height bound in any **one common chart**
extends to every vertex.  The known vectors may be rescaled individually in that chart.
The separation premise on `W` is exactly what minimum degree and `o(n)` deletions provide.
The conclusion is again up to an individual scalar. -/
theorem recover_missing {ι : Type*} [DecidableEq ι] (G : Web ι) (P : ι → I → F)
    {W : Finset ι} {B C : ℝ} (H : F → ℝ)
    (hmul : ∀ a b, H (a*b) ≤ H a+H b) (hsub : ∀ a b, H (a-b) ≤ H a+H b+C)
    (hrare : ∀ x ∈ G.sites, (G.sites \ W).card+1 < (G.star x).card)
    (hW : ∀ w ∈ W, ∀ i, H (P w i) ≤ B)
    (hne : ∀ v∈G.sites, P v ≠ 0)
    (hfaith : ∀ x∈G.sites, ∀ y∈G.sites, x ≠ y → ∀ a : F, P x ≠ a • P y)
    (hline : ∀ e∈G.edges, ∀ s∈e, ∀ t∈e, s≠t → ∀ x∈G.sites,
      (x∈e ↔ ∃ a b : F, P x=a • P s+b • P t)) :
    ∀ x∈G.sites, ∃ r : F, r ≠ 0 ∧ ∀ i, H (r*P x i) ≤ 32*B+11*C := by
  classical
  intro x hx
  have hB := G.star_le_clean_add W x
  have hrare' := hrare x hx
  obtain ⟨e,he,f,hf,hef⟩ := one_lt_card.mp (show 1 < (G.clean W x).card by omega)
  obtain ⟨e₀,he⟩ := mem_filter.mp he
  obtain ⟨e₀,hxe⟩ := mem_filter.mp e₀
  obtain ⟨f₀,hf⟩ := mem_filter.mp hf
  obtain ⟨f₀,hxf⟩ := mem_filter.mp f₀
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (show 1 < (e.erase x).card by
    rw [card_erase_of_mem hxe,G.four e e₀]; decide)
  obtain ⟨s,hs,t,ht,hst⟩ := one_lt_card.mp (show 1 < (f.erase x).card by
    rw [card_erase_of_mem hxf,G.four f f₀]; decide)
  obtain ⟨vx,hve⟩ := mem_erase.mp hv
  have hue := (mem_erase.mp hu).2
  have hsf := (mem_erase.mp hs).2
  have htf := (mem_erase.mp ht).2
  have hvs := G.supported e e₀ hve
  obtain ⟨a,b,hab⟩ := (hline e e₀ u hue v hve huv x hx).mp hxe
  obtain ⟨c,d,hcd⟩ := (hline f f₀ s hsf t htf hst x hx).mp hxf
  have ha : a ≠ 0 := by
    rintro rfl
    exact hfaith x hx v hvs vx.symm b (by simpa using hab)
  have hvf : v ∉ f := fun h => hef (G.unique e₀ f₀ vx hve hxe h hxf)
  exact intersection_low hmul hsub (hW _ (hf hs)) (hW _ (hf ht)) (hW _ (he hu)) (hW _ (he hv))
    (hne _ (G.supported f f₀ hsf))
    (hfaith t (G.supported f f₀ htf) s (G.supported f f₀ hsf) hst.symm)
    (fun a b h => hvf ((hline f f₀ s hsf t htf hst v hvs).mpr ⟨a,b,h⟩)) ha hab hcd

end Recovery
end
end Erdos101.HeightCover14

#print axioms Erdos101.HeightCover14.full_cover
#print axioms Erdos101.HeightCover14.recover_missing
