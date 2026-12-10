import FormalConjecturesUtil

/-! # A dense first-separating site cut with diffuse directional controls

Each nontrivial subset of a finite site roster admits a proper partition. On the
true marks crossing that partition, the two *child* labels determine the direction.
The partitions need not come from a discrete valuation or have bounded arity or
height. A quadratic potential pays for large splits; small exits are charged to the
original sites, not to the number of ancestor levels.
-/
namespace Erdos104.SiteCutBudget
open Finset
open scoped Classical
noncomputable section

variable {V E K P A : Type*}

/-- Joint fiber cap imposed only on marks in `M`. -/
def PairCap (M : Finset E) (f : E → V) (g : E → K) (μ : ℕ) : Prop :=
  ∀ i j, (M.filter fun e => f e=i ∧ g e=j).card ≤ μ

/-- Marks whose two given site slots belong to the indicated rosters. -/
def rect (M : Finset E) (b c : E → V) (U W : Finset V) :=
  M.filter (fun e => b e∈U ∧ c e∈W)

/-- One child and the true crossing marks of a site partition. -/
def child (U : Finset V) (θ : V → P) (i : P) := U.filter (fun x => θ x=i)
def cross (M : Finset E) (b c : E → V) (U : Finset V) (θ : V → P) :=
  (rect M b c U U).filter (fun e => θ (b e) ≠ θ (c e))

lemma rect_bound {M : Finset E} {b c : E → V} {μ : ℕ} (h : PairCap M b c μ) (U W : Finset V) :
    (rect M b c U W).card ≤ μ*(U.card*W.card) := by
  classical
  rw [← card_product]
  apply card_le_mul_card_image_of_maps_to (f:=fun e => (b e,c e))
  · intro e he; exact mem_product.mpr (mem_filter.mp he).2
  · intro p _
    refine (card_le_card ?_).trans (h p.1 p.2)
    intro e he; obtain ⟨he,hp⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_filter.mp he).1,Prod.ext_iff.mp hp⟩

/-- A composite tag has at most the label-fiber multiplicity times the original
site/control pair cap, even when `M` is a strict subset of an earlier mark family. -/
lemma relabel {M : Finset E} {b : E → V} {a : E → A} (x : A → K) {μ s : ℕ}
    (cap : PairCap M b a μ) (dup : ∀ j, ((M.image a).filter fun i => x i=j).card ≤ s) :
    PairCap M b (x ∘ a) (μ*s) := by
  classical
  intro i j
  refine (card_le_mul_card_image_of_maps_to (f:=a) (t:=(M.image a).filter fun l => x l=j)
    (fun e he => mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp he).1,(mem_filter.mp he).2.2⟩) μ
    (fun k _ => ?_)).trans (Nat.mul_le_mul_left _ (dup j))
  refine (card_le_card ?_).trans (cap i k)
  intro e he; obtain ⟨he,ha⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.1,ha⟩

/-- With the other child fixed, every exiting site's control tag is fixed. -/
private lemma exit_bound {M X : Finset E} {f : E → V} {t : E → K} (U : Finset V) (tag : V → K) {σ : ℕ}
    (cap : PairCap M f t σ) (sub : X ⊆ M) (hits : ∀ e∈X, f e∈U) (one : ∀ e∈X, t e=tag (f e)) :
    X.card ≤ σ*U.card := by
  classical
  apply card_le_mul_card_image_of_maps_to hits
  intro u _; refine (card_le_card ?_).trans (cap u (tag u))
  intro e he; obtain ⟨he,hu⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨sub he,hu,(one e he).trans (congrArg tag hu)⟩

private lemma cells_card (U : Finset V) (θ : V → P) : (∑ p∈U.image θ,(child U θ p).card) = U.card := by
  classical
  change (∑ p∈U.image θ, (U.filter fun i => θ i = p).card) = _
  rw [sum_card_fiberwise_eq_card_filter U (U.image θ) θ,filter_true_of_mem (fun _ h => mem_image_of_mem _ h)]

private lemma partition (M : Finset E) (b c : E → V) (U : Finset V) (θ : V → P) :
    (rect M b c U U).card = (cross M b c U θ).card + ∑ p∈U.image θ, (rect M b c (child U θ p) (child U θ p)).card := by
  classical
  let X := rect M b c U U
  let Y := X.filter (fun e => θ (b e)=θ (c e))
  have hv (p : P) : rect M b c (child U θ p) (child U θ p) = Y.filter (fun e => θ (b e)=p) := by
    ext e; simp only [Y,X,rect,child,mem_filter]
    constructor
    · rintro ⟨h,⟨hb,h₁⟩,hc,h₂⟩; exact ⟨⟨⟨h,hb,hc⟩,h₁.trans h₂.symm⟩,h₁⟩
    · rintro ⟨⟨⟨h,hb,hc⟩,he⟩,h₁⟩; exact ⟨h,⟨hb,h₁⟩,hc,he.symm.trans h₁⟩
  simp only [hv]
  rw [sum_card_fiberwise_eq_card_filter Y (U.image θ) (fun e => θ (b e))]
  rw [filter_true_of_mem (s:=Y) (fun e he => mem_image_of_mem θ (mem_filter.mp (mem_filter.mp he).1).2.1)]
  exact (card_filter_add_card_filter_not (s:=X) (fun e => θ (b e)=θ (c e))).symm.trans (Nat.add_comm ..)

private lemma rect_union (M : Finset E) (b c : E → V) (U D : Finset V) :
    (rect M b c U U).card ≤ (rect M b c D D).card + (rect M b c (U\D) (U\D)).card +
      (rect M b c (U\D) D).card + (rect M b c D (U\D)).card := by
  classical
  have H : rect M b c U U ⊆ rect M b c D D ∪ rect M b c (U\D) (U\D) ∪ rect M b c (U\D) D ∪ rect M b c D (U\D) := by
    intro e he
    obtain ⟨h,hb,hc⟩ := mem_filter.mp he
    by_cases ab : b e∈D <;> by_cases ac : c e∈D <;> simp [rect,h,hb,hc,ab,ac]
  calc _ ≤ _ := card_le_card H
       _ ≤ _ := by grw [card_union_le,card_union_le,card_union_le]

/-- A suitable cut of `U`: all fibers are strict subrosters, and the true
crossings admit one tag per ordered child pair. `Good` can remember additional
geometric data without modifying the counting proof. -/
def Cuts (M : Finset E) (b c : E → V) (t : E → K) (dec : P → P → K)
    (U : Finset V) (θ : V → P) : Prop :=
  (∀ p, (child U θ p).card < U.card) ∧
  ∀ e∈cross M b c U θ, t e=dec (θ (b e)) (θ (c e))

private lemma near_bound {M : Finset E} {b c : E → V} {t : E → K} {dec : P → P → K}
    {U : Finset V} {θ : V → P} (p : P) (hc : Cuts M b c t dec U θ) {μ σ T : ℕ}
    (bc : PairCap M b c μ) (bt : PairCap M b t σ) (ct : PairCap M c t σ)
    (small : (U\child U θ p).card ≤ T) :
    let D := child U θ p; let R := U\D
    (rect M b c U U).card ≤ (rect M b c D D).card + (μ*T+2*σ)*R.card := by
  classical
  let D := child U θ p
  let R := U\D
  have inn {i} (h : i∈D) : i∈U ∧ θ i=p := (mem_filter.mp h)
  have out {i} (h : i∈R) : i∈U ∧ θ i≠p := by
    obtain ⟨hi,hd⟩ := mem_sdiff.mp h; exact ⟨hi,fun he => hd (mem_filter.mpr ⟨hi,he⟩)⟩
  have left : (rect M b c R D).card ≤ σ*R.card := by
    apply exit_bound R (fun i => dec (θ i) p) bt (filter_subset ..) (fun _ he => (mem_filter.mp he).2.1)
    intro e he; obtain ⟨hm,hb,hd⟩ := mem_filter.mp he; obtain ⟨hu,hne⟩ := out hb; obtain ⟨hv,eq⟩ := inn hd
    exact (hc.2 _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hm,hu,hv⟩,fun h => hne (h.trans eq)⟩)).trans (congrArg _ eq)
  have right : (rect M b c D R).card ≤ σ*R.card := by
    apply exit_bound R (fun i => dec p (θ i)) ct (filter_subset ..) (fun _ he => (mem_filter.mp he).2.2)
    intro e he; obtain ⟨hm,hd,hb⟩ := mem_filter.mp he; obtain ⟨hv,hne⟩ := out hb; obtain ⟨hu,eq⟩ := inn hd
    exact (hc.2 _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hm,hu,hv⟩,fun h => hne (h.symm.trans eq)⟩)).trans (congrArg (fun i => dec i _) eq)
  have rem : (rect M b c R R).card ≤ μ*(T*R.card) :=
    (rect_bound bc R R).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ small))
  have h := rect_union M b c U D
  change _ ≤ (rect M b c D D).card + (μ*T+2*σ)*R.card
  grw [h,rem,left,right]; ring_nf; omega

private lemma drop (U : Finset V) (θ : V → P) (p : P) (big : ∀ i∈U.image θ, (child U θ i).card ≤ (child U θ p).card)
    {T : ℕ} (far : T ≤ (U\child U θ p).card) :
    T^2 + (∑ i∈U.image θ, (child U θ i).card^2) ≤ U.card^2 := by
  classical
  have hsz : (U\child U θ p).card + (child U θ p).card = U.card := card_sdiff_add_card_eq_card (filter_subset ..)
  have hb : (∑ i∈U.image θ, (child U θ i).card^2) ≤ (child U θ p).card*U.card := by
    calc _ ≤ ∑ i∈U.image θ, (child U θ p).card*(child U θ i).card :=
           sum_le_sum (fun i hi => by rw [pow_two]; exact Nat.mul_le_mul_right _ (big i hi))
         _ = _ := by rw [←mul_sum,cells_card]
  calc _ ≤ (U\child U θ p).card*U.card + (child U θ p).card*U.card :=
         Nat.add_le_add (by rw [pow_two]; exact Nat.mul_le_mul far (by omega)) hb
       _ = _ := by rw [←Nat.add_mul,hsz,pow_two]

/-- If every accessible split carries at most `q` crossings, all inherited
subrosters obey the same linear-plus-quadratic potential. The direction-site
cap `σ` is a cap on genuine marks, not a bound on the number of child labels. -/
theorem potential {M : Finset E} {b c : E → V} {t : E → K} {dec : P → P → K} {S : Finset V}
    (Good : Finset V → (V → P) → Prop) {μ σ q T : ℕ} (hT : 0<T)
    (bc : PairCap M b c μ) (bt : PairCap M b t σ) (ct : PairCap M c t σ)
    (split : ∀ U⊆S, 1<U.card → ∃ θ : V → P, Good U θ ∧ Cuts M b c t dec U θ)
    (cap : ∀ U⊆S, 1<U.card → ∀ θ, Good U θ → Cuts M b c t dec U θ → (cross M b c U θ).card ≤ q) :
    ∀ U⊆S, T^2*(rect M b c U U).card ≤ (μ*T+2*σ)*T^2*U.card+q*U.card^2 := by
  classical
  intro U
  induction U using strongInductionOn with
  | _ U ih =>
    intro hUS
    let B := μ*T+2*σ
    by_cases hbig : 1<U.card
    · obtain ⟨θ,good,valid⟩ := split U hUS hbig
      obtain ⟨p,_,largest⟩ := exists_max_image (U.image θ) (fun i => (child U θ i).card)
        ((card_pos.mp (by omega : 0<U.card)).image θ)
      let D := child U θ p
      let R := U\D
      have sub (i : P) : child U θ i ⊆ U := filter_subset ..
      have recurs (i : P) : T^2*(rect M b c (child U θ i) (child U θ i)).card ≤ B*T^2*(child U θ i).card+q*(child U θ i).card^2 := ih (child U θ i) ((sub i).ssubset_of_ne (fun h => (Nat.ne_of_lt (valid.1 i)) (congrArg Finset.card h))) ((sub i).trans hUS)
      have size : R.card+D.card=U.card := card_sdiff_add_card_eq_card (sub p)
      by_cases tiny : R.card ≤ T
      · have pay := near_bound p valid bc bt ct tiny
        have hsq : q*D.card^2 ≤ q*U.card^2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card (sub p)) 2)
        calc T^2*(rect M b c U U).card ≤ T^2*((rect M b c D D).card + B*R.card) := Nat.mul_le_mul_left _ pay
             _ = T^2*(rect M b c D D).card + B*T^2*R.card := by ring
             _ ≤ B*T^2*D.card + q*D.card^2 + B*T^2*R.card := Nat.add_le_add_right (recurs p) _
             _ = B*T^2*U.card + q*D.card^2 := by rw [←size]; ring
             _ ≤ _ := Nat.add_le_add_left hsq _
      · have hd := drop U θ p largest (T:=T) (show T ≤ R.card from (not_le.mp tiny).le)
        have hr := sum_le_sum (s:=U.image θ) (fun i _ => recurs i)
        have hc := cap U hUS hbig θ good valid
        calc T^2*(rect M b c U U).card = T^2*(cross M b c U θ).card + ∑ i∈U.image θ, T^2*(rect M b c (child U θ i) (child U θ i)).card := by
               rw [partition M b c U θ,Nat.mul_add,mul_sum]
             _ ≤ T^2*q + ∑ i∈U.image θ, (B*T^2*(child U θ i).card+q*(child U θ i).card^2) :=
               Nat.add_le_add (Nat.mul_le_mul_left _ hc) hr
             _ = B*T^2*U.card + q*(T^2+∑ i∈U.image θ,(child U θ i).card^2) := by
               rw [sum_add_distrib,←mul_sum,←mul_sum,cells_card]; ring
             _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _
    · have hu : U.card≤T := by omega
      calc _ ≤ T^2*(μ*(U.card*U.card)) := Nat.mul_le_mul_left _ (rect_bound bc U U)
           _ ≤ T^2*(μ*(T*U.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hu))
           _ ≤ _ := by nlinarith only [Nat.zero_le (2*σ*T^2*U.card),Nat.zero_le (q*U.card^2)]

/-- A single *true* first-separating chart captures a positive fraction of
all pairs. This version exposes the two size inequalities on the scale `T`. -/
theorem concentrate {M : Finset E} {b c : E → V} {t : E → K} {dec : P → P → K} {S : Finset V}
    (Good : Finset V → (V → P) → Prop) {μ σ j T L n : ℕ} (hn : 0<n) (hT : 0<T)
    (roles : ∀ e∈M, b e∈S ∧ c e∈S) (size : S.card ≤ 2*n) (mass : n^2 ≤ j*M.card)
    (bc : PairCap M b c μ) (bt : PairCap M b t σ) (ct : PairCap M c t σ)
    (split : ∀ U⊆S, 1<U.card → ∃ θ : V → P, Good U θ ∧ Cuts M b c t dec U θ)
    (scale : n ≤ L*T) (afford : 4*j*(μ*T+2*σ) ≤ n) :
    ∃ U⊆S, 1<U.card ∧ ∃ θ : V → P, Good U θ ∧ Cuts M b c t dec U θ ∧
      n^2 ≤ 8*j*L^2*(cross M b c U θ).card := by
  classical
  let R (m : ℕ) := m=0 ∨ ∃ U⊆S, 1<U.card ∧ ∃ θ : V → P, Good U θ ∧ Cuts M b c t dec U θ ∧ m=(cross M b c U θ).card
  let Q := Nat.findGreatest R M.card
  have hQ : R Q := Nat.findGreatest_spec (Nat.zero_le M.card) (show R 0 from Or.inl rfl)
  have cap (U) (hs : U⊆S) (hu : 1<U.card) (θ) (g : Good U θ) (v : Cuts M b c t dec U θ) :
      (cross M b c U θ).card ≤ Q :=
    Nat.le_findGreatest (card_le_card ((filter_subset ..).trans (filter_subset ..) : cross M b c U θ ⊆ M))
      (show R _ from Or.inr ⟨U,hs,hu,θ,g,v,rfl⟩)
  have pot := potential Good hT bc bt ct split cap S Subset.rfl
  have eq : rect M b c S S = M := filter_true_of_mem roles
  rw [eq] at pot
  let B := μ*T+2*σ
  have model : T^2*n^2 ≤ j*(B*T^2*(2*n)+Q*(2*n)^2) := by
    calc _ ≤ T^2*(j*M.card) := Nat.mul_le_mul_left _ mass
         _ = j*(T^2*M.card) := by ring
         _ ≤ j*(B*T^2*S.card+Q*S.card^2) := Nat.mul_le_mul_left _ pot
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ size)
           (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size 2)))
  have fee := Nat.mul_le_mul_right (T^2*n) (show 4*j*B≤n from afford)
  have share : T^2 ≤ 8*j*Q := Nat.le_of_mul_le_mul_right (c:=n^2) (by nlinarith only [fee,model]) (by positivity)
  have large : n^2 ≤ 8*j*L^2*Q := by
    calc _ ≤ (L*T)^2 := Nat.pow_le_pow_left scale 2
         _ = L^2*T^2 := mul_pow ..
         _ ≤ L^2*(8*j*Q) := Nat.mul_le_mul_left _ share
         _ = _ := by ring
  rcases hQ with h|⟨U,hs,hu,θ,g,v,eq⟩
  · simp [h] at large; omega
  · exact ⟨U,hs,hu,θ,g,v,eq ▸ large⟩

end
end Erdos104.SiteCutBudget
