import Submission.ShadowMarkedCount

/-! Marked wedges, the source cutoff, and separation of the five positions by
one coloring on the actual host. No passage back from a graph cover is needed. -/
namespace Shadow713.Marked
open Finset SimpleGraph Function Moment
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem fixed_cut {A V : Type*} [Fintype V] (S : Finset A) (v : A → Fin 5 → V)
    (hv : ∀ a ∈ S, Injective (v a)) : ∃ c : V → Fin 5,
    (S.card : ℝ)/3125 ≤ (S.filter fun a ↦ ∀ i, c (v a i) = i).card := by
  let P (a : A) (c : V → Fin 5) := ∀ i, c (v a i) = i
  have pp (a : A) (ha : a ∈ S) : prob (P a) = 1/3125 := by
    let U := univ.image (v a)
    let g := invFun (v a)
    have hg : LeftInverse g (v a) := leftInverse_invFun (hv a ha)
    have he : P a = fun c ↦ ∀ x ∈ U, c x = g x := by
      ext c; constructor
      · intro hh x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; rw [hg]; apply hh
      · intro hh i; exact (hh (v a i) (mem_image_of_mem _ (mem_univ _))).trans (hg i)
    rw [he,prob_restrict U (fun x y ↦ y = g x)]; simp only [prob_eq_value,prod_const]
    rw [card_image_of_injective _ (hv a ha)]; norm_num
  let Q (c : V → Fin 5) := (S.filter fun a ↦ P a c).card
  have hsum : ∑ c, (Q c : ℝ) = ∑ a ∈ S, ∑ c, bit (P a c) := by
    rw [sum_comm]; apply sum_congr rfl; intro c _; (simp [Q,bit]; congr 1; ext; simp)
  have htot : ∑ _c : V → Fin 5, (S.card : ℝ)/3125 ≤ ∑ c, (Q c : ℝ) := by
    rw [hsum]; have he (a) (ha : a ∈ S) : ∑ c, bit (P a c) = (Fintype.card (V → Fin 5) : ℝ)/3125 := by
      have hp := pp a ha; rw [prob,avg,div_eq_iff (by exact_mod_cast Fintype.card_ne_zero)] at hp; linarith
    rw [sum_congr rfl he]; simp; linarith
  obtain ⟨c,_,hc⟩ := exists_le_of_sum_le univ_nonempty htot; exact ⟨c,hc⟩

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {R : Finset (V × V)}

structure Prescription (G : SimpleGraph V) (R : Finset (V × V)) where
  m : V → V → V
  off : ∀ x y, (x,y) ∈ R → x ≠ y
  edge : ∀ x y, (x,y) ∈ R → G.Adj x (m x y) ∧ G.Adj y (m x y)

variable (p : Prescription G R)

def ends (R : Finset (V × V)) (x : V) := univ.filter fun a ↦ (x,a) ∈ R
abbrev Word (V : Type*) := Σ _ : V, V × V

def wedges (R : Finset (V × V)) : Finset (Word V) := univ.sigma fun x ↦ ends R x ×ˢ ends R x
@[simp] theorem mem_wedges (w : Word V) : w ∈ wedges R ↔ (w.1,w.2.1) ∈ R ∧ (w.1,w.2.2) ∈ R := by
  simp [wedges,ends]

include p in
theorem marked_count {d : ℕ} (hd : ∀ v, deg G v ≤ d) : R.card ≤ Fintype.card V*d^2 := by
  have h := by_fibres R univ Prod.fst (d^2) (fun _ _ ↦ mem_univ _) (by
    intro x _; refine le_trans (card_le_card_of_injOn (t := ball₂ G x) Prod.snd ?_ ?_) (ball₂_card hd x)
    · intro ⟨y,z⟩ hh; obtain ⟨hm,rfl⟩ := mem_filter.mp hh; exact mem_ball₂ (p.edge _ _ hm).1 (p.edge _ _ hm).2
    · rintro ⟨y,z⟩ hh ⟨u,v⟩ hh' he; exact Prod.ext ((mem_filter.mp hh).2.trans (mem_filter.mp hh').2.symm) he)
  simpa using h

theorem wedge_lower : (R.card : ℝ)^2 ≤ Fintype.card V * ((wedges R).card : ℝ) := by
  have h : R.card ≤ (univ.sigma (ends R)).card := by
    apply card_le_card_of_injOn (fun a : V × V ↦ Sigma.mk a.1 a.2)
    · intro a ha; simpa [ends] using ha
    · intro a _ b _ e; exact Prod.ext (congrArg Sigma.fst e) (congrArg (fun s : Σ _ : V, V ↦ s.2) e)
  have h' : (R.card : ℝ) ≤ ∑ x, ((ends R x).card : ℝ) := by rw [card_sigma] at h; exact_mod_cast h
  calc
    _ ≤ (∑ x, ((ends R x).card : ℝ))^2 := pow_le_pow_left₀ (by positivity) h' _
    _ ≤ _ := by simpa [wedges,card_sigma,sq] using pow_sum_le_card_mul_sum_pow (s := univ)
                        (f := fun x ↦ ((ends R x).card : ℝ)) (fun _ _ ↦ by positivity) 1

def lab (w : Word V) : Fin 5 → V := ![w.2.1,p.m w.1 w.2.1,w.1,p.m w.1 w.2.2,w.2.2]

def CleanWord (w : Word V) := p.m w.1 w.2.1 ≠ p.m w.1 w.2.2 ∧ p.m w.1 w.2.1 ≠ w.2.2 ∧ p.m w.1 w.2.2 ≠ w.2.1

private theorem lab_inj {w : Word V} (hw : w ∈ wedges R) (hh : CleanWord p w) : Injective (lab p w) := by
  obtain ⟨hx,hy⟩ := (mem_wedges w).mp hw
  have h1 := (p.edge _ _ hx).1.ne; have h2 := (p.edge _ _ hx).2.ne
  have h3 := (p.edge _ _ hy).1.ne; have h4 := (p.edge _ _ hy).2.ne
  have h5 := p.off _ _ hx; have h6 := p.off _ _ hy
  rcases hh with ⟨h7,h8,h9⟩
  have h10 : w.2.1 ≠ w.2.2 := fun e ↦ h7 (congrArg (p.m w.1) e)
  intro i j e; fin_cases i <;> fin_cases j <;> first | rfl | (dsimp [lab] at e; solve_by_elim [False.elim,Ne.symm])

private def lineLoss := (wedges R).filter fun w ↦ p.m w.1 w.2.1 = p.m w.1 w.2.2
private def crossLoss (R : Finset (V × V)) (m : V → V → V) := (wedges R).filter fun w ↦ m w.1 w.2.1 = w.2.2
private def flipW (w : Word V) : Word V := ⟨w.1,w.2.swap⟩
private theorem flip_mem {w : Word V} (h : w ∈ wedges R) : flipW w ∈ wedges R := (mem_wedges _).mpr ((mem_wedges _).mp h).symm
omit [Fintype V] in
private theorem flip_clean {w : Word V} (h : CleanWord p w) : CleanWord p (flipW w) := ⟨h.1.symm,h.2.2,h.2.1⟩

private theorem lineLoss_card {d : ℕ} (hd : ∀ v, deg G v ≤ d) : (lineLoss p).card ≤ Fintype.card V*d^3 := by
  refine (by_fibres _ univ (fun w : Word V ↦ p.m w.1 w.2.1) (d^3) (fun _ _ ↦ mem_univ _) ?_).trans_eq (by simp)
  intro q _; refine (card_le_card_of_injOn (t := nbr G q ×ˢ nbr G q ×ˢ nbr G q) (fun w : Word V ↦ (w.1,w.2)) ?_ ?_).trans ?_
  · intro w hw; obtain ⟨hw,hq⟩ := mem_filter.mp hw; obtain ⟨hw,he⟩ := mem_filter.mp hw
    obtain ⟨hx,hy⟩ := (mem_wedges w).mp hw
    change (w.1,w.2) ∈ nbr G q ×ˢ nbr G q ×ˢ nbr G q; simp only [mem_product,mem_nbr]; rw [← hq]; exact ⟨(p.edge _ _ hx).1.symm,(p.edge _ _ hx).2.symm,he ▸ (p.edge _ _ hy).2.symm⟩
  · rintro ⟨x,o,z⟩ _ ⟨y,u,v⟩ _ he; simpa using he
  · simp only [card_product,card_nbr]; calc _ = (deg G q)^3 := by ring
                                            _ ≤ _ := Nat.pow_le_pow_left (hd _) _

private theorem crossLoss_card : (crossLoss R p.m).card ≤ R.card := by
  apply card_le_card_of_injOn (fun w : Word V ↦ (w.1,w.2.1))
  · exact fun w h ↦ ((mem_wedges _).mp (mem_filter.mp h).1).1
  · rintro ⟨x,o,z⟩ hw ⟨y,u,v⟩ hw' he
    have h₁ := (mem_filter.mp hw).2; have h₂ := (mem_filter.mp hw').2
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    simp_all

private def badWin (L : ℕ) := (wedges R).filter fun w ↦ CleanWord p w ∧ L < P3 G (p.m w.1 w.2.1) w.2.2

theorem window_path {w : Word V} (hw : w ∈ wedges R) (h : CleanWord p w) :
    Path3 G (p.m w.1 w.2.1) w.1 (p.m w.1 w.2.2) w.2.2 := by
  obtain ⟨hx,hy⟩ := (mem_wedges _).mp hw
  exact ⟨(p.edge _ _ hx).1.symm,(p.edge _ _ hy).1,(p.edge _ _ hy).2.symm,h.2.1,h.1,p.off _ _ hy⟩

private theorem badWin_card {d : ℕ} (hd : ∀ v, deg G v ≤ d) (L : ℕ) : (badWin p L).card ≤ tail3 G L*d := by
  let f (w : Word V) : Σ _ : V × V, V × V := ⟨(p.m w.1 w.2.1,w.2.2),(w.1,p.m w.1 w.2.2)⟩
  refine (by_fibres _ (heavy G L) f d ?_ ?_).trans_eq (by rw [heavy_card])
  · intro w hw; obtain ⟨hw,h,hl⟩ := mem_filter.mp hw; exact mem_heavy (window_path p hw h) hl
  · rintro ⟨⟨g,z⟩,x,h⟩ _; refine (card_le_card_of_injOn (t := nbr G g) (fun w : Word V ↦ w.2.1) ?_ ?_).trans (hd _)
    · intro w hw; simp only [mem_coe,mem_filter] at hw; obtain ⟨hw,e⟩ := hw
      have eg : p.m w.1 w.2.1 = g := congrArg (fun s : Σ _ : V × V, V × V ↦ s.1.1) e
      exact (mem_nbr ..).mpr (eg ▸ (p.edge _ _ ((mem_wedges _).mp (mem_filter.mp hw).1).1).2.symm)
    · rintro ⟨a,b,c⟩ ha ⟨a',b',c'⟩ ha' he
      simp only [mem_coe,mem_filter] at ha ha'
      have eq := ha.2.trans ha'.2.symm
      have ex : a = a' := congrArg (fun s : Σ _ : V × V, V × V ↦ s.2.1) eq
      have ez : c = c' := congrArg (fun s : Σ _ : V × V, V × V ↦ s.1.2) eq
      dsimp at he; subst_vars; rfl

def Kept (L : ℕ) (w : Word V) := CleanWord p w ∧ P3 G (p.m w.1 w.2.1) w.2.2 ≤ L ∧ P3 G (p.m w.1 w.2.2) w.2.1 ≤ L

def kept (L : ℕ) := (wedges R).filter (Kept p L)

/-- The two source windows each cost at most one degree times the tail. -/
theorem source_budget {d : ℕ} (hd : ∀ v, deg G v ≤ d) (L : ℕ) :
    (wedges R).card ≤ (kept p L).card + Fintype.card V*d^3 + 2*R.card + 2*(tail3 G L*d) := by
  let C := crossLoss R p.m; let B := badWin p L
  have hsub : wedges R ⊆ kept p L ∪ lineLoss p ∪ C ∪ C.image flipW ∪ B ∪ B.image flipW := by
    intro w hw
    simp only [mem_union]; by_cases h1 : p.m w.1 w.2.1 = p.m w.1 w.2.2
    · have : w ∈ lineLoss p := mem_filter.mpr ⟨hw,h1⟩; tauto
    by_cases h2 : p.m w.1 w.2.1 = w.2.2
    · have : w ∈ C := mem_filter.mpr ⟨hw,h2⟩; tauto
    by_cases h3 : p.m w.1 w.2.2 = w.2.1
    · have e : flipW w ∈ C := mem_filter.mpr ⟨flip_mem hw,h3⟩
      have : w ∈ C.image flipW := mem_image_of_mem flipW e; tauto
    have h : CleanWord p w := ⟨h1,h2,h3⟩
    by_cases h4 : P3 G (p.m w.1 w.2.1) w.2.2 ≤ L
    · by_cases h5 : P3 G (p.m w.1 w.2.2) w.2.1 ≤ L
      · have : w ∈ kept p L := mem_filter.mpr ⟨hw,h,h4,h5⟩; tauto
      · have e : flipW w ∈ B := mem_filter.mpr ⟨flip_mem hw,flip_clean p h,lt_of_not_ge h5⟩
        have : w ∈ B.image flipW := mem_image_of_mem flipW e; tauto
    · have : w ∈ B := mem_filter.mpr ⟨hw,h,lt_of_not_ge h4⟩; tauto
  grw [card_le_card hsub,card_union_le,card_union_le,card_union_le,card_union_le,card_union_le,
    card_image_le,card_image_le,lineLoss_card p hd,show C.card ≤ R.card from crossLoss_card p,
    show B.card ≤ tail3 G L*d from badWin_card p hd L]; omega

/-- Entry lists on the *original* host. The coloring is on vertices, not on
occurrences of a vertex. `o,g,x,h,z` have colors `0,1,2,3,4`. -/
def block (L : ℕ) (c : V → Fin 5) (o z : V) := univ.filter fun x ↦
  let w : Word V := ⟨x,o,z⟩
  w ∈ kept p L ∧ ∀ i, c (lab p w i) = i

theorem source_cut (L : ℕ) : ∃ c : V → Fin 5,
    ((kept p L).card : ℝ)/3125 ≤ ∑ oz : V × V, ((block p L c oz.1 oz.2).card : ℝ) := by
  obtain ⟨c,hc⟩ := fixed_cut (kept p L) (lab p) fun w hw ↦ lab_inj p (mem_filter.mp hw).1 (mem_filter.mp hw).2.1
  refine ⟨c,hc.trans ?_⟩
  have h := card_le_card_of_injOn (s := (kept p L).filter fun w ↦ ∀ i, c (lab p w i) = i)
    (t := univ.sigma fun oz : V × V ↦ block p L c oz.1 oz.2)
    (fun w : Word V ↦ Sigma.mk w.2 w.1) (by intro w hw; simpa [block] using hw) (by
      rintro ⟨x,a⟩ _ ⟨y,b⟩ _ he; cases he; rfl)
  rw [card_sigma] at h; exact_mod_cast h

end
end Shadow713.Marked
