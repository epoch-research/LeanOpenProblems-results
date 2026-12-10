import Submission.Proof713.Latin713.Basic

namespace Erdos713.Latin
open scoped Classical
open Finset

namespace GroupCompletion

noncomputable section
variable {X : Type*} [Fintype X] {S : Finset (Equiv.Perm X)}

/-- The quantitative hypotheses for completing the rows. -/
structure Hyp (S : Finset (Equiv.Perm X)) : Prop where
  nonempty : S.Nonempty
  separated : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (9/10 : ℝ) ≤ hd p q
  invol : ∀ p ∈ S, hd (p*p) 1 ≤ 1/1000
  commute : ∀ p ∈ S, ∀ q ∈ S, hd (p*q) (q*p) ≤ 1/1000
  many : ∀ p ∈ S, 99*S.card ≤ 100*(matchingRows S p (1/1000)).card

abbrev Word (S : Finset (Equiv.Perm X)) := ↥S × ↥S

def eval (w : Word S) : Equiv.Perm X := w.1.val * w.2.val

lemma mem_matching {u r : Equiv.Perm X} {e : ℝ} :
    r ∈ matchingRows S u e ↔ r ∈ S ∧ ∃ q ∈ S, hd (u*r) q ≤ e := by
  exact mem_filter

lemma matching_sub (u : Equiv.Perm X) (e : ℝ) : matchingRows S u e ⊆ S :=
  filter_subset _ _

/-- Extend the partial matching map to a total function; only its values on
`matchingRows` will be used. -/
def target (S : Finset (Equiv.Perm X)) (u : Equiv.Perm X) (e : ℝ) (r : Equiv.Perm X) :
    Equiv.Perm X :=
  if h : ∃ q ∈ S, hd (u*r) q ≤ e then h.choose else r

lemma target_spec {u r : Equiv.Perm X} {e : ℝ} (h : r ∈ matchingRows S u e) :
    target S u e r ∈ S ∧ hd (u*r) (target S u e r) ≤ e := by
  have hex := (mem_matching.mp h).2
  simpa only [target, dif_pos hex] using hex.choose_spec

/-- Chain three Hamming-distance estimates. -/
lemma dist_via (a b c d : Equiv.Perm X) :
    hd a d ≤ hd a b + hd b c + hd c d :=
  (hd_triangle a c d).trans (add_le_add (hd_triangle a b c) le_rfl)

lemma target_inj (H : Hyp S) (u : Equiv.Perm X) {e : ℝ} (he : 2*e < 9/10) :
    Set.InjOn (target S u e) (matchingRows S u e : Set (Equiv.Perm X)) := by
  intro a ha b hb hab
  have h₁ := (target_spec ha).2
  have h₂ := (target_spec hb).2
  by_contra h
  have hsep := H.separated a (mem_matching.mp ha).1 b (mem_matching.mp hb).1 h
  have ht := hd_triangle (u*a) (target S u e a) (u*b)
  rw [hd_mul_left, hab, hd_comm (target S u e b) (u*b)] at ht
  rw [hab] at h₁
  linarith

/-- At most the sum of the two failure counts is lost under composition. -/
lemma card_comp (H : Hyp S) (u v : Equiv.Perm X) (a b : ℝ) (hb : 2*b < 9/10) :
    (matchingRows S u a).card + (matchingRows S v b).card ≤
      S.card + (matchingRows S (u*v) (a+b)).card := by
  classical
  let A := matchingRows S u a
  let B := matchingRows S v b
  let C := matchingRows S (u*v) (a+b)
  have maps : Set.MapsTo (target S v b) (↑(B \ C)) (↑(S \ A)) := by
    intro r hr
    obtain ⟨hrB, hrC⟩ := mem_sdiff.mp hr
    obtain ⟨hmS, hdist⟩ := target_spec hrB
    refine mem_sdiff.mpr ⟨hmS, fun hA => hrC ?_⟩
    obtain ⟨q, hq, hqu⟩ := (mem_matching.mp hA).2
    refine mem_matching.mpr ⟨(mem_matching.mp hrB).1, q, hq, ?_⟩
    have htri := hd_triangle (u*(v*r)) (u*(target S v b r)) q
    rw [hd_mul_left] at htri
    rw [mul_assoc]
    linarith
  have inj : Set.InjOn (target S v b) (↑(B \ C)) :=
    (target_inj H v hb).mono (fun _ hr => (mem_sdiff.mp hr).1)
  have hbd := card_le_card_of_injOn _ maps inj
  have hA := card_sdiff_add_card_eq_card (matching_sub (S := S) u a)
  change (S \ A).card + A.card = S.card at hA
  have hB : B.card ≤ (B \ C).card + C.card := card_le_card_sdiff_add_card
  change A.card + B.card ≤ S.card + C.card
  omega

lemma many_two (H : Hyp S) (w : Word S) :
    98*S.card ≤ 100*(matchingRows S (eval w) (2/1000)).card := by
  have h := card_comp H w.1.val w.2.val (1/1000) (1/1000) (by norm_num)
  rw [show (1/1000 : ℝ) + 1/1000 = 2/1000 by norm_num] at h
  have h₁ := H.many w.1.val w.1.property
  have h₂ := H.many w.2.val w.2.property
  change 98*S.card ≤ 100*(matchingRows S (w.1.val * w.2.val) (2/1000)).card
  omega

lemma many_four (H : Hyp S) (w z : Word S) :
    96*S.card ≤ 100*(matchingRows S (eval w * eval z) (4/1000)).card := by
  have h := card_comp H (eval w) (eval z) (2/1000) (2/1000) (by norm_num)
  rw [show (2/1000 : ℝ) + 2/1000 = 4/1000 by norm_num] at h
  have h₁ := many_two H w
  have h₂ := many_two H z
  omega

lemma common_match (H : Hyp S) (w z : Word S) :
    ∃ r ∈ matchingRows S (eval w) (2/1000), r ∈ matchingRows S (eval z) (2/1000) := by
  classical
  let A := matchingRows S (eval w) (2/1000)
  let B := matchingRows S (eval z) (2/1000)
  by_contra! hn
  have hsub : A ⊆ S \ B := fun _ hr => mem_sdiff.mpr ⟨(mem_matching.mp hr).1, hn _ hr⟩
  have hbad := card_le_card hsub
  have hsum : (S \ B).card + B.card = S.card :=
    card_sdiff_add_card_eq_card (matching_sub _ _)
  have hpos := card_pos.mpr H.nonempty
  have ha : 98*S.card ≤ 100*A.card := many_two H w
  have hb : 98*S.card ≤ 100*B.card := many_two H z
  omega

/-- On two-letter words, a distance below the threshold is actually tiny. -/
lemma gap (H : Hyp S) (w z : Word S) (h : hd (eval w) (eval z) < 1/2) :
    hd (eval w) (eval z) ≤ 4/1000 := by
  obtain ⟨r, hw, hz⟩ := common_match H w z
  obtain ⟨a, ha, hwa⟩ := (mem_matching.mp hw).2
  obtain ⟨b, hb, hzb⟩ := (mem_matching.mp hz).2
  have hab : a = b := by
    by_contra hn
    have hsep := H.separated a ha b hb hn
    have ht := dist_via a (eval w*r) (eval z*r) b
    rw [hd_mul_right, hd_comm a (eval w*r)] at ht
    linarith
  subst b
  have ht := hd_triangle (eval w*r) a (eval z*r)
  rw [hd_mul_right, hd_comm a (eval z*r)] at ht
  linarith

/-- Match a four-letter word on one more row, then cancel that row using
its near-involution property. -/
lemma shorten (H : Hyp S) (w z : Word S) :
    ∃ t : Word S, hd (eval t) (eval w * eval z) ≤ 5/1000 := by
  let u := eval w * eval z
  have hm := many_four H w z
  have hpos := card_pos.mpr H.nonempty
  obtain ⟨r, hr⟩ : (matchingRows S u (4/1000)).Nonempty := card_pos.mp (by dsimp [u]; omega)
  obtain ⟨hrS, q, hq, hdq⟩ := mem_matching.mp hr
  refine ⟨(⟨q, hq⟩, ⟨r, hrS⟩), ?_⟩
  change hd (q*r) u ≤ 5/1000
  have hi := H.invol r hrS
  have ht := hd_triangle (q*r) ((u*r)*r) u
  rw [hd_mul_right, hd_comm q (u*r), mul_assoc u r r,
    show hd (u*(r*r)) u = hd (r*r) 1 by simpa using hd_mul_left u (r*r) 1] at ht
  linarith

/-- Equivalence of two-letter words is tested at the fixed threshold 1/2. -/
def wordSetoid (H : Hyp S) : Setoid (Word S) where
  r w z := hd (eval w) (eval z) < 1/2
  iseqv := {
    refl := fun w => by simp
    symm := fun {w z} h => by simpa only [hd_comm (eval z) (eval w)] using h
    trans := fun {w z t} hw hz => by
      have h₁ := gap H w z hw
      have h₂ := gap H z t hz
      linarith only [hd_triangle (eval w) (eval z) (eval t), h₁, h₂] }

abbrev Q (H : Hyp S) := Quotient (wordSetoid H)

def cls (H : Hyp S) (w : Word S) : Q H := Quotient.mk _ w

/-- Use one representative per class. Only the estimates below, not any
compatibility of the arbitrary choice of representatives, will be needed. -/
def value {H : Hyp S} (a : Q H) : Equiv.Perm X := eval a.out

lemma value_cls (H : Hyp S) (w : Word S) : hd (value (cls H w)) (eval w) ≤ 4/1000 :=
  gap H _ w (Quotient.mk_out (s := wordSetoid H) w)

lemma q_ext {H : Hyp S} {a b : Q H} (h : hd (value a) (value b) < 1/2) : a = b :=
  calc a = cls H a.out := a.out_eq.symm
       _ = cls H b.out := Quotient.sound h
       _ = b := b.out_eq

/-- Multiply the representatives and shorten the result back to two letters. -/
def qmul {H : Hyp S} (a b : Q H) : Q H :=
  cls H (shorten H a.out b.out).choose

lemma value_mul {H : Hyp S} (a b : Q H) :
    hd (value (qmul a b)) (value a * value b) ≤ 9/1000 := by
  let w := (shorten H a.out b.out).choose
  have hs : hd (eval w) (value a * value b) ≤ 5/1000 := (shorten H a.out b.out).choose_spec
  change hd (value (cls H w)) (value a * value b) ≤ _
  linarith only [hd_triangle (value (cls H w)) (eval w) (value a * value b), value_cls H w, hs]

def base (H : Hyp S) : ↥S := ⟨H.nonempty.choose, H.nonempty.choose_spec⟩

def qone (H : Hyp S) : Q H := cls H (base H, base H)

lemma value_one (H : Hyp S) : hd (value (qone H)) 1 ≤ 5/1000 := by
  let w : Word S := (base H, base H)
  have hi : hd (eval w) 1 ≤ 1/1000 := H.invol _ (base H).property
  change hd (value (cls H w)) 1 ≤ _
  linarith only [hd_triangle (value (cls H w)) (eval w) 1, value_cls H w, hi]

lemma qmul_assoc {H : Hyp S} (a b c : Q H) : qmul (qmul a b) c = qmul a (qmul b c) := by
  apply q_ext
  have hl := hd_triangle (value (qmul (qmul a b) c)) (value (qmul a b)*value c)
    ((value a*value b)*value c)
  have hr := hd_triangle (value (qmul a (qmul b c))) (value a*value (qmul b c))
    (value a*(value b*value c))
  rw [hd_mul_right] at hl
  rw [hd_mul_left] at hr
  rw [mul_assoc (value a) (value b) (value c)] at hl
  have ht := hd_triangle (value (qmul (qmul a b) c)) (value a*(value b*value c))
    (value (qmul a (qmul b c)))
  rw [hd_comm (value a*(value b*value c)) _] at ht
  linarith only [hl, hr, ht, value_mul (qmul a b) c, value_mul a b,
    value_mul a (qmul b c), value_mul b c]

lemma qone_mul {H : Hyp S} (a : Q H) : qmul (qone H) a = a := by
  apply q_ext
  have hu : hd (value (qone H)*value a) (value a) = hd (value (qone H)) 1 := by
    simpa only [one_mul] using hd_mul_right (value (qone H)) 1 (value a)
  have ht := hd_triangle (value (qmul (qone H) a)) (value (qone H)*value a) (value a)
  rw [hu] at ht
  linarith only [ht, value_one H, value_mul (qone H) a]

/-- A single interchange of the middle letters is enough to square a word. -/
lemma eval_square (H : Hyp S) (w : Word S) : hd (eval w * eval w) 1 ≤ 3/1000 := by
  let a := w.1.val
  let b := w.2.val
  have swap : hd ((a*b)*(a*b)) ((a*a)*(b*b)) = hd (b*a) (a*b) := by
    calc hd ((a*b)*(a*b)) ((a*a)*(b*b)) = hd ((a*(b*a))*b) ((a*(a*b))*b) := by
           simp only [mul_assoc]
         _ = _ := by rw [hd_mul_right, hd_mul_left]
  have hs := hd_mul_mul_le (a*a) (b*b) 1 1
  simp only [one_mul] at hs
  have ht := hd_triangle ((a*b)*(a*b)) ((a*a)*(b*b)) 1
  rw [swap] at ht
  change hd ((a*b)*(a*b)) 1 ≤ _
  linarith only [ht, hs, H.commute b w.2.property a w.1.property,
    H.invol a w.1.property, H.invol b w.2.property]

lemma qmul_self {H : Hyp S} (a : Q H) : qmul a a = qone H := by
  apply q_ext
  have hs : hd (value a * value a) 1 ≤ 3/1000 := eval_square H a.out
  have ht := dist_via (value (qmul a a)) (value a * value a) 1 (value (qone H))
  rw [hd_comm 1 _] at ht
  linarith only [ht, value_mul a a, hs, value_one H]

/-- The quotient is an exact elementary abelian 2-group: inversion is the
identity, so commutativity also follows from reversing inverses of products. -/
@[instance_reducible] def completionGroup (H : Hyp S) : CommGroup (Q H) := by
  letI : Mul (Q H) := ⟨qmul⟩
  letI : One (Q H) := ⟨qone H⟩
  letI : Inv (Q H) := ⟨id⟩
  letI : Group (Q H) := Group.ofLeftAxioms qmul_assoc qone_mul qmul_self
  exact CommGroup.mk (fun a b => calc
    a*b = (a*b)⁻¹ := rfl
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b*a := rfl)

lemma card_lower (H : Hyp S) [Fintype (Q H)] : S.card ≤ Fintype.card (Q H) := by
  let f (r : ↥S) := cls H (base H, r)
  have hinj : Function.Injective f := by
    intro x y hxy
    have hh := Quotient.exact (s := wordSetoid H) hxy
    change hd ((base H).val * x.val) ((base H).val * y.val) < 1/2 at hh
    rw [hd_mul_left] at hh
    apply Subtype.ext
    by_contra hn
    linarith only [hh, H.separated x x.property y y.property hn]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj

abbrev good {H : Hyp S} (a : Q H) := matchingRows S (value a) (2/1000)

abbrev Witness (H : Hyp S) := Σ a : Q H, ↥(good a)

/-- Encode a class with a good test row by the ordered pair of its input and
output rows. Each pair decodes to at most one class. -/
def encode {H : Hyp S} (x : Witness H) : Word S :=
  (⟨x.2.val, (mem_matching.mp x.2.property).1⟩,
   ⟨target S (value x.1) (2/1000) x.2.val, (target_spec x.2.property).1⟩)

lemma encode_inj (H : Hyp S) : Function.Injective (encode (H := H)) := by
  rintro ⟨a, r⟩ ⟨b, s⟩ h
  have hrs : r.val = s.val := congrArg (fun w : Word S => w.1.val) h
  have htgt : target S (value a) (2/1000) r.val = target S (value b) (2/1000) s.val :=
    congrArg (fun w : Word S => w.2.val) h
  have hab : a = b := by
    apply q_ext
    have h₁ := (target_spec r.property).2
    have h₂ := (target_spec s.property).2
    have ht := hd_triangle (value a*r.val) (target S (value a) (2/1000) r.val) (value b*r.val)
    rw [hd_mul_right, htgt, hrs, hd_comm (target S (value b) _ s.val) _] at ht
    rw [htgt, hrs] at h₁
    linarith only [ht, h₁, h₂]
  subst b
  cases Subtype.ext hrs
  rfl

lemma card_upper (H : Hyp S) [Fintype (Q H)] : 9*Fintype.card (Q H) ≤ 10*S.card := by
  classical
  have hbd := Fintype.card_le_of_injective _ (encode_inj H)
  change Fintype.card (Σ g : Q H, ↥(good g)) ≤ Fintype.card (↥S × ↥S) at hbd
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe] at hbd
  have per (g : Q H) : 9*S.card ≤ 10*(good g).card := by
    have hg : 98*S.card ≤ 100*(good g).card := many_two H g.out
    omega
  have bound : (9*Fintype.card (Q H))*S.card ≤ (10*S.card)*S.card := calc
    _ = ∑ _ : Q H, 9*S.card := by simp [Nat.mul_comm, Nat.mul_assoc]
    _ ≤ ∑ g : Q H, 10*(good g).card := sum_le_sum (fun i _ => per i)
    _ = 10 * ∑ g : Q H, (good g).card := (mul_sum _ _ _).symm
    _ ≤ 10*(S.card*S.card) := Nat.mul_le_mul_left _ hbd
    _ = _ := (Nat.mul_assoc _ _ _).symm
  exact Nat.le_of_mul_le_mul_right bound (card_pos.mpr H.nonempty)

end
end GroupCompletion

/-- Completing the approximately matching rows gives an elementary abelian
2-group of order between `S.card` and `(10/9) * S.card`. -/
theorem row_group_order {X : Type*} [Fintype X] (S : Finset (Equiv.Perm X)) (hne : S.Nonempty)
    (sep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (9/10:ℝ) ≤ hd p q)
    (inv : ∀ p ∈ S, hd (p*p) 1 ≤ 1/1000)
    (comm : ∀ p ∈ S, ∀ q ∈ S, hd (p*q) (q*p) ≤ 1/1000)
    (hm : ∀ p ∈ S, 99*S.card ≤ 100*(matchingRows S p (1/1000)).card) :
    ∃ k : ℕ, S.card ≤ 2^k ∧ 9*2^k ≤ 10*S.card := by
  classical
  let H : GroupCompletion.Hyp S := ⟨hne, sep, inv, comm, hm⟩
  let _ : Fintype (GroupCompletion.Q H) := Fintype.ofFinite _
  let _ := GroupCompletion.completionGroup H
  have hp : IsPGroup 2 (GroupCompletion.Q H) := by
    intro a
    refine ⟨1, ?_⟩
    rw [pow_one, pow_two]
    exact GroupCompletion.qmul_self a
  obtain ⟨k, hk⟩ := hp.exists_card_eq
  rw [Nat.card_eq_fintype_card] at hk
  exact ⟨k, hk ▸ GroupCompletion.card_lower H, hk ▸ GroupCompletion.card_upper H⟩

end Erdos713.Latin
