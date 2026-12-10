import Submission.SeqAPI
import Submission.BlockSubdivision
import Submission.BlockTemplate

/-! # The block threshold and the bounded-ball exception

Uniformly over bounded partitions, only `o(n^(3/2))` blocks can have a flag of
within-block degree sum strictly above eight. For bounded-degree partner graphs we
also count flags with an overlap or with *any* offense across the two balls.
The only asymptotic hypothesis is `TailBound`.
-/
namespace E713
namespace Block
open Finset SimpleGraph Function Capture
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- Compose the private lift with the actual color seats of the support. -/
theorem doubleStarLift {G : SimpleGraph V} (S : Stars G) {J : Net V} (sub : J ⊆ S.E)
    (m : Model J S.spread (treeSide coreSide) (treeLink coreLink)) : Nonempty (H.Copy G) := by
  let addr := Template.address S.d
  let base (x : HV) := m.lab (addr x).1
  let ink (x : HV) := (addr x).2
  let f (x : HV) := S.seat (base x) (ink x)
  have live (x : HV) : S.active (base x) := by
    obtain ⟨y,h|h⟩ := m.live (addr x).1
    · exact (S.sides (sub h)).2.2.1
    · exact (S.sides (sub h)).2.2.2
  have fit (x : HV) : ink x < (if S.spread (base x) then 4-S.d.val else 5+S.d.val) := by
    dsimp only [base]; rw [m.shore]; exact Template.fits S.d x
  have inj : Injective f := by
    intro x y eq
    obtain ⟨hb,hi⟩ := S.inj (live x) (live y) (fit x) (fit y) eq
    exact Template.address_injective S.d (Prod.ext (m.lab.injective hb) hi)
  have rel {a b : HV} (h : (a.1 = b.1 ∧ localRel a.2 b.2) ∨ outerRel a b) : G.Adj (f a) (f b) := by
    obtain ⟨r,zero⟩ := Template.realizes S.d h
    have h₁ := fit a; have h₂ := fit b
    rcases m.link _ _ r with e|e
    · have s := S.sides (sub e); change S.spread (base a) = true ∧ S.spread (base b) = false ∧ _ at s
      exact S.star (sub e) (by simpa only [s.1,if_true] using h₁) (by simpa only [s.2.1,Bool.false_eq_true,if_false] using h₂) zero
    · have s := S.sides (sub e); change S.spread (base b) = true ∧ S.spread (base a) = false ∧ _ at s
      exact (S.star (sub e) (by simpa only [s.1,if_true] using h₂) (by simpa only [s.2.1,Bool.false_eq_true,if_false] using h₁) zero.symm).symm
  exact ⟨{ toHom := ⟨f, fun h => h.2.elim rel (fun e => (rel e).symm)⟩, injective' := inj }⟩

/-- Uniform little-o bound for supports with this colored double star. -/
theorem sparseStars (hu : TailBound) (D δ : ℝ) (hD : 0 < D) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (S : Stars G), H.Free G →
    DegTrim D G → N₀ ≤ Fintype.card V → (S.E.card:ℝ) < δ * size32 (Fintype.card V) := by
  obtain ⟨N₀,force⟩ := denseShadow hu D δ hD hδ treeBudget
  refine ⟨N₀,fun G S free trim size => lt_of_not_ge fun dense => ?_⟩
  obtain ⟨J,sub,big,⟨m⟩⟩ := force G S free trim size dense
  obtain ⟨t⟩ := growShadow m (fun _ _ h => ⟨(S.sides (sub h)).1,(S.sides (sub h)).2.1⟩) big
  exact free (doubleStarLift S sub t)

private lemma linear_error (c : ℕ) (η : ℝ) (hη : 0 < η) : ∃ N₀ : ℕ, ∀ n ≥ N₀,
    (n:ℝ)*c ≤ η * size32 n := by
  refine ⟨⌈((c:ℝ)/η)^2⌉₊,fun n hn => ?_⟩
  have h := Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
  have cap := (div_le_iff₀ hη).mp h
  calc _ ≤ (n:ℝ)*(Real.sqrt n*η) := by gcongr
       _ = _ := by ring

/-- The partition/ball argument in its incidence-bounded form. Both the forward
and backward multiplicities of the classes may be any fixed constant. -/
theorem classesBound (hu : TailBound) (D ε : ℝ) (B : ℕ) (hD : 0 < D) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (C : Classes V B), H.Free G →
    DegTrim D G → N₀ ≤ Fintype.card V → ((offenses C G).card:ℝ) ≤ ε * size32 (Fintype.card V) := by
  let c := cutCost B
  let δ := (ε/2)/((c:ℝ)+1)
  have hδ : 0 < δ := div_pos (half_pos hε) (by positivity)
  obtain ⟨N₁,small⟩ := sparseStars hu D δ hD hδ
  obtain ⟨N₂,lin⟩ := linear_error (B^2) (ε/2) (half_pos hε)
  refine ⟨max N₁ N₂,?_⟩
  intro W _ G C free trim size
  let n := Fintype.card W
  have hlin := lin n (by omega); have nn : 0 ≤ size32 n := by unfold size32; positivity
  rcases extract C G with h|⟨S,h,_⟩
  · have hr : ((offenses C G).card:ℝ) ≤ (n:ℝ)*(B^2:ℕ) := by exact_mod_cast h
    exact (hr.trans hlin).trans (mul_le_mul_of_nonneg_right (half_le_self hε.le) nn)
  have hr : ((offenses C G).card:ℝ) ≤ (n:ℝ)*(B^2:ℕ) + (c:ℝ)*S.E.card := by exact_mod_cast h
  have sc : (S.E.card:ℝ) ≤ δ * size32 n := (small G S free trim (by omega)).le
  have cc : (c:ℝ)*δ ≤ ε/2 := calc
    _ ≤ ((c:ℝ)+1)*δ := by gcongr; linarith
    _ = _ := by dsimp [δ]; field_simp
  have cost : (c:ℝ)*S.E.card ≤ (ε/2)*size32 n := calc
    _ ≤ (c:ℝ)*(δ*size32 n) := by gcongr
    _ = _ := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right cc nn
  linarith only [hr,hlin,cost]

/-- Fibers of a bounded partition (the names of the classes need not be vertices). -/
def fibers {I : Type*} (π : V → I) (B : ℕ) (h : ∀ i, (univ.filter fun x => π x = i).card ≤ B) : Classes V B where
  box x := univ.filter (fun y => π y = π x)
  self := by simp
  size := fun x => h (π x)
  back := fun x => (card_le_card (t := univ.filter (fun y => π y = π x)) (fun y hy =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp hy).2).2.symm⟩)).trans (h (π x))

/-- Oriented interclass blocks containing an offending flag. No multiplicity of
flags in the same block is needed for this count. -/
def offendingBlocks {I : Type*} (G : SimpleGraph V) (π : V → I) : Finset (I × I) :=
  (univ.filter (fun e : V × V => π e.1 ≠ π e.2 ∧ G.Adj e.1 e.2 ∧
    8 < (N G e.1 ∩ univ.filter (fun y => π y = π e.2)).card + (N G e.2 ∩ univ.filter (fun y => π y = π e.1)).card)).image
      (fun e => (π e.1,π e.2))

theorem partitionBound (hu : TailBound) (D ε : ℝ) (B : ℕ) (hD : 0 < D) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V I : Type} [Fintype V] (G : SimpleGraph V) (π : V → I),
    (∀ i, (univ.filter fun x => π x = i).card ≤ B) → H.Free G → DegTrim D G → N₀ ≤ Fintype.card V →
    ((offendingBlocks G π).card:ℝ) ≤ ε * size32 (Fintype.card V) := by
  obtain ⟨N₀,bound⟩ := classesBound hu D ε B hD hε
  refine ⟨N₀,fun G π b free trim size => ?_⟩
  apply le_trans _ (bound G (fibers π B b) free trim size)
  apply Nat.cast_le.mpr
  unfold offendingBlocks; apply card_image_le.trans; apply card_le_card
  rintro ⟨x,y⟩ he; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.2⟩

/-- Enlarge a class at `x` to include every original class containing `x`.
This permits moving the representatives from ball centers to an offending flag. -/
def halo {B : ℕ} (C : Classes V B) : Classes V (B^2) := by
  let box (x : V) := (univ.filter fun u => x ∈ C.box u).biUnion C.box
  have mem (x y : V) : y ∈ box x ↔ ∃ u, x ∈ C.box u ∧ y ∈ C.box u := by simp [box]
  have cap (x : V) : (box x).card ≤ B^2 := (card_biUnion_le_card_mul _ _ B fun u _ => C.size u).trans (by simpa [sq] using Nat.mul_le_mul_right B (C.back x))
  refine ⟨box,fun x => (mem x x).mpr ⟨x,C.self x,C.self x⟩,cap,fun x => ?_⟩
  apply (card_le_card (t := box x) ?_).trans (cap x)
  intro y hy; obtain ⟨u,hy',hx⟩ := (mem y x).mp (mem_filter.mp hy).2; exact (mem x y).mpr ⟨u,hx,hy'⟩

def suspect {B : ℕ} (C : Classes V B) (G : SimpleGraph V) := univ.filter (fun e : V × V => G.Adj e.1 e.2 ∧
  (e.2 ∈ C.conflict e.1 ∨ ∃ x ∈ C.box e.1, ∃ y ∈ C.box e.2, G.Adj x y ∧ 8 < localDeg C G x e.2 + localDeg C G y e.1))

private lemma suspect_count {B : ℕ} (C : Classes V B) (G : SimpleGraph V) :
    (suspect C G).card ≤ Fintype.card V*B^2 + (offenses (halo C) G).card*B^2 := by
  let near := pairs (fun x y => y ∈ C.conflict x) univ univ
  have close : near.card ≤ Fintype.card V*B^2 := by
    rw [show near.card = _ from card_pairs ..]; simpa [row] using sum_le_sum (s := univ) (fun x _ => conflict_size C x)
  let pre (x : V) := univ.filter fun u => x ∈ C.box u
  let blocks (e : V × V) := pre e.1 ×ˢ pre e.2
  have hbox {x u : V} (h : x ∈ C.box u) : C.box u ⊆ (halo C).box x := fun _ hz =>
    mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,h⟩,hz⟩
  have cov : suspect C G ⊆ near ∪ (offenses (halo C) G).biUnion blocks := by
    rintro ⟨u,v⟩ he; rcases (mem_filter.mp he).2.2 with h|⟨x,hx,y,hy,xy,big⟩
    · exact mem_union_left _ (by simpa [near,pairs] using h)
    apply mem_union_right; apply mem_biUnion.mpr; refine ⟨(x,y),mem_filter.mpr ⟨mem_univ _,xy,?_⟩,by simp [blocks,pre,hx,hy]⟩
    exact big.trans_le (Nat.add_le_add (card_le_card (inter_subset_inter_left (hbox hy))) (card_le_card (inter_subset_inter_left (hbox hx))))
  apply (card_le_card cov).trans ((card_union_le ..).trans (Nat.add_le_add close ?_))
  exact card_biUnion_le_card_mul _ _ _ (fun e _ => by simpa [blocks,sq] using Nat.mul_le_mul (C.back e.1) (C.back e.2))

/-- Strong form of the first paragraph of §5: except for few flags the classes are
disjoint and the whole block between them is free of offenses. -/
theorem suspectBound (hu : TailBound) (D ε : ℝ) (B : ℕ) (hD : 0 < D) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (C : Classes V B), H.Free G →
    DegTrim D G → N₀ ≤ Fintype.card V → ((suspect C G).card:ℝ) ≤ ε * size32 (Fintype.card V) := by
  let c := B^2
  let δ := (ε/2)/((c:ℝ)+1)
  have dp : 0 < δ := div_pos (half_pos hε) (by positivity)
  obtain ⟨N₁,bd⟩ := classesBound hu D δ c hD dp
  obtain ⟨N₂,lin⟩ := linear_error c (ε/2) (half_pos hε)
  refine ⟨max N₁ N₂,?_⟩
  intro W _ G C free trim size
  let n := Fintype.card W
  have h := bd G (halo C) free trim (by omega); have near := lin n (by omega)
  have count : ((suspect C G).card:ℝ) ≤ (n:ℝ)*c + (offenses (halo C) G).card*(c:ℝ) := by exact_mod_cast suspect_count C G
  have nn : 0 ≤ size32 n := by unfold size32; positivity
  have pay : ((offenses (halo C) G).card:ℝ)*(c:ℝ) ≤ ε/2*size32 n := calc
    _ ≤ (δ*size32 n)*((c:ℝ)+1) := mul_le_mul h (by linarith) (by positivity) (mul_nonneg dp.le nn)
    _ = _ := by dsimp [δ]; field_simp
  linarith only [pay,near,count]

/-- Failure of disjointness or of the degree-sum test *somewhere* across the balls.
The counted pair is always an oriented edge of the tested graph. -/
def badBallBlocks (G P : SimpleGraph V) (R : ℕ) := univ.filter (fun e : V × V => G.Adj e.1 e.2 ∧
  (¬Disjoint (ball P R e.1) (ball P R e.2) ∨ ∃ x ∈ ball P R e.1, ∃ y ∈ ball P R e.2, G.Adj x y ∧
    8 < (N G x ∩ ball P R e.2).card + (N G y ∩ ball P R e.1).card))

theorem wholeBallBound (hu : TailBound) (D ε : ℝ) (K R : ℕ) (hD : 0 < D) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] (G P : SimpleGraph V), H.Free G → N₀ ≤ Fintype.card V → DegTrim D G →
    (∀ x, P.degree x ≤ K) → ((badBallBlocks G P R).card:ℝ) ≤ ε * size32 (Fintype.card V) := by
  obtain ⟨N₀,bd⟩ := suspectBound hu D ε ((K+1)^R) hD hε
  refine ⟨N₀,fun G P free size trim deg => ?_⟩
  let C := ballClasses P K R deg
  apply le_trans _ (bd G C free trim size); apply Nat.cast_le.mpr; apply card_le_card
  rintro ⟨u,v⟩ h; obtain ⟨uv,bad⟩ := (mem_filter.mp h).2
  refine mem_filter.mpr ⟨mem_univ _,uv,bad.imp (fun ov => ?_) id⟩
  exact (mem_conflict C).mpr (Finset.not_disjoint_iff.mp ov)

end
end Block

open Finset SimpleGraph Block
open scoped Classical

/-- For every fixed-degree trim and fixed bounded-degree partner-ball radius, the
number of oriented flags failing the degree-sum budget is `o(n^(3/2))`. -/
theorem ballBound_of_tail (hu : TailBound) : BallBound := by
  intro D ε K R hD hε
  obtain ⟨N₀,bd⟩ := classesBound hu D ε ((K+1)^R) hD hε
  exact ⟨N₀,fun G P free size trim deg => bd G (ballClasses P K R deg) free trim size⟩

end E713
