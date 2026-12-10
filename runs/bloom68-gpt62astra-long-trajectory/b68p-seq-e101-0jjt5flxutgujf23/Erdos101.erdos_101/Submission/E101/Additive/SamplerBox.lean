import Submission.E101.Additive.SamplerGrowth
import Submission.E101.Additive.SamplerRestriction

/-! # Assigned sampling on scalar coefficient boxes

The cost `boxCost k d` is paid **before** the side `L` is specified. The
separate crop threshold `cropSize k d L` may grow very rapidly with `L`.
-/
noncomputable section
open Finset
open scoped Classical Pointwise
namespace E101.Terminal.Sampler

/-- Power-basis digit reading, also usable before testing independence of the powers. -/
def digit {d L : ℕ} (t : ℝ) (i : Fin d → Fin L) : ℝ := ∑ r, (i r).val * t^r.val

def powerBox (t : ℝ) (d L : ℕ) := univ.image (digit (d := d) (L := L) t)

theorem powerBox_mem_field {t : ℝ} {d L : ℕ} {a : ℝ} (ha : a ∈ powerBox t d L) :
    a ∈ Subfield.closure ({t} : Set ℝ) := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact Subfield.sum_mem _ fun r _ => Subfield.mul_mem _ (natCast_mem _ _) (Subfield.pow_mem _
    (Subfield.subset_closure (by simp)) _)

theorem powerBox_card (t : ℝ) (L : ℕ) :
    (powerBox t (minpoly ℚ t).natDegree L).card = L^(minpoly ℚ t).natDegree := by
  apply (card_image_of_injective _ ?_).trans (by simp)
  intro i j e
  have eqn : ∑ r, ((i r).val : ℚ) • t^(r : ℕ) = ∑ r, ((j r).val : ℚ) • t^(r : ℕ) := by
    simpa only [digit,Rat.smul_def,Rat.cast_natCast,smul_eq_mul] using e
  funext r; apply Fin.ext
  exact_mod_cast (linearIndependent_pow (K := ℚ) t).eq_coords_of_eq eqn r

/-- Average fiber without floors or divisions. -/
theorem heavy_fiber {α β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β) (hT : T.Nonempty) (f : α → β)
    (maps : ∀ a ∈ S, f a ∈ T) : ∃ b ∈ T, S.card ≤ T.card*(S.filter (f · = b)).card := by
  obtain ⟨b,hb,hm⟩ := T.exists_max_image (fun x => (S.filter (f · = x)).card) hT
  refine ⟨b,hb,?_⟩
  rw [mul_comm]; exact card_le_mul_card_image_of_maps_to maps _ hm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- All starts in one role cost a fixed-order growth bound, irrespective of side length. -/
private theorem start_list {t : ℝ} {g : V} {X U : Finset V} {d L M : ℕ} (sub : X ⊆ U)
    (hU : U.Nonempty) (hd : (U-U).card ≤ M*U.card)
    (digits : ∀ (r : Fin d) (j : Fin L), j.val • ((t^r.val) • g) ∈ (X-X)-(X-X)) :
    ∃ S : Finset V, S.card ≤ M^(4*d+1)*U.card ∧
      ∀ a ∈ U, ∀ i ∈ powerBox t d L, a-i • g ∈ S ∧ a+i • g ∈ S := by
  let H := (2*d) • U - (2*d) • U
  have into : (X-X)-(X-X) ⊆ (U-U)-(U-U) := sub_subset_sub (sub_subset_sub sub sub) (sub_subset_sub sub sub)
  have shape : d • ((U-U)-(U-U)) = H := by
    dsimp [H]; simp only [sub_eq_add_neg,neg_add_rev,neg_neg,nsmul_add,←neg_nsmul,
      show 2*d = d+d by omega, add_nsmul]
    simp only [add_assoc,add_left_comm,add_comm]
  have inside {i} (hi : i ∈ powerBox t d L) : i • g ∈ H := by
    obtain ⟨I,_,rfl⟩ := mem_image.mp hi
    rw [←shape,mem_nsmul]
    refine ⟨fun r => ⟨_,into (digits r (I r))⟩,?_⟩
    simp only [List.sum_ofFn,digit,sum_smul,mul_smul,Nat.cast_smul_eq_nsmul]
  have cost : (U+H).card ≤ M^(4*d+1)*U.card := by
    have eqn : U+H = (2*d+1) • U - (2*d) • U := by
      dsimp [H]; simp only [succ_nsmul,sub_eq_add_neg]; ac_rfl
    rw [eqn,show 4*d+1=(2*d+1)+(2*d) by omega]; exact growth hU hd _ _
  refine ⟨U+H,cost,fun a ha i hi => ⟨?_,add_mem_add ha (inside hi)⟩⟩
  obtain ⟨x,hx,y,hy,e⟩ := mem_sub.mp (inside hi)
  have neg : -(i • g) ∈ H := by rw [←e,neg_sub]; exact sub_mem_sub hy hx
  simpa only [sub_eq_add_neg] using add_mem_add ha neg

/-- The actual assigned scalar pairs at fixed offsets. -/
def patch {t : ℝ} {k n : ℕ} (T : Table V t k n) (B : Finset ℝ) (s u g : V) :=
  (B ×ˢ B).filter fun w => (s+w.1 • g,u+w.2 • g) ∈ T.cells

theorem mem_patch {t : ℝ} {k n : ℕ} {T : Table V t k n} {B : Finset ℝ} {s u g : V} {w : ℝ × ℝ} :
    w ∈ patch T B s u g ↔ w ∈ B ×ˢ B ∧ (s+w.1 • g,u+w.2 • g) ∈ T.cells := mem_filter

/-- Translate averaging on the original cells, with reflected right bank. -/
private theorem average {t : ℝ} {k n : ℕ} (T : Table V t k n) {U Y S : Finset V} {B : Finset ℝ}
    {c g : V} {M C : ℕ} (hn : 0 < n) (hB : B.Nonempty) (reflect : ∀ b ∈ Y, c-b ∈ U)
    (dense : n*n ≤ M*((U ×ˢ Y).filter (· ∈ T.cells)).card) (cost : S.card ≤ C*n)
    (maps : ∀ a ∈ U, ∀ i ∈ B, a-i • g ∈ S ∧ a+i • g ∈ S) :
    ∃ s u, B.card^2 ≤ (M*C^2)*(patch T B s u g).card := by
  let E := (U ×ˢ Y).filter (· ∈ T.cells)
  let jobs := E ×ˢ (B ×ˢ B)
  let start (p : (V × V) × (ℝ × ℝ)) := (p.1.1 - p.2.1 • g, c-p.1.2 + p.2.2 • g)
  have into : ∀ p ∈ jobs, start p ∈ S ×ˢ S := by
    intro p hp
    obtain ⟨he,hi,hj⟩ := (mem_product.mp hp).imp_right mem_product.mp
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp he).1
    exact mk_mem_product (maps _ ha _ hi).1 (maps _ (reflect _ hb) _ hj).2
  have hE : E.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.mul_pos hn hn).trans_le dense))
  obtain ⟨p,hp⟩ := hE.product (hB.product hB)
  obtain ⟨⟨s,v⟩,_,h⟩ := heavy_fiber jobs (S ×ˢ S) ⟨_,into p hp⟩ start into
  have fb : (jobs.filter (start · = (s,v))).card ≤ (patch T B s (c-v) g).card := by
    apply card_le_card_of_injOn Prod.snd
    · rintro ⟨⟨a,b⟩,i,j⟩ hp
      obtain ⟨hj,eqn⟩ := mem_filter.mp hp
      obtain ⟨he,hi⟩ := mem_product.mp hj
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eqn
      apply mem_filter.mpr ⟨hi,?_⟩
      convert (mem_filter.mp he).2 using 1; dsimp [start]; congr 1 <;> abel
    · rintro ⟨⟨a,b⟩,i,j⟩ hp ⟨⟨a',b'⟩,i',j'⟩ hq ij
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ij
      have e := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
      have ea := sub_left_inj.mp e₁
      have eb := sub_right_inj.mp (add_right_cancel e₂)
      exact Prod.ext (Prod.ext ea eb) rfl
  refine ⟨s,c-v,Nat.le_of_mul_le_mul_left (c := n*n) ?_ (Nat.mul_pos hn hn)⟩
  calc
    _ ≤ (M*E.card)*B.card^2 := Nat.mul_le_mul_right _ dense
    _ = M*jobs.card := by simp [jobs,pow_two,mul_assoc]
    _ ≤ M*((S ×ˢ S).card*(jobs.filter (start · = (s,v))).card) := Nat.mul_le_mul_left _ h
    _ ≤ M*((C*n*(C*n))*(patch T B s (c-v) g).card) := by rw [card_product]; gcongr
    _ = _ := by ring

/-- The reciprocal density, independent of the requested side length. -/
def boxCost (k d : ℕ) := restrictionCost k * (restrictionCost k ^ (4*d+1))^2

/-- A sufficient crop threshold for this particular requested side length. -/
def cropSize (k d L : ℕ) := restrictionCost k * colors ((restrictionCost k)^2) d L + 1

/-- Both lists are sampled with the *same* nonzero physical direction. The
theorem holds even for a truncated power list not spanning the scalar field. -/
theorem dense_box {t : ℝ} (ht : t ≠ 0) {k n : ℕ} (hk : 0 < k) (d L : ℕ) (hL : 0 < L)
    (T : Table V t k n) (large : cropSize k d L ≤ n) :
    ∃ (s u g : V), g ≠ 0 ∧ (powerBox t d L).card^2 ≤
      boxCost k d * (patch T (powerBox t d L) s u g).card := by
  let M := restrictionCost k
  have hn : 0 < n := (Nat.succ_pos _).trans_le large
  obtain ⟨U,Y,c,e,uA,_,us,ys,ud,both,mass⟩ := restrict_table T hk hn
  let X := Y.image (c-·)
  have xc : X.card = Y.card := card_image_of_injective _ (sub_right_injective)
  have sub : X ⊆ U := by rintro x hx; obtain ⟨b,hb,rfl⟩ := mem_image.mp hx; exact (both _ hb).1
  have un := (card_le_card uA).trans T.sizeA
  have bound : (U-U).card ≤ M^2*X.card := calc
    _ ≤ M*U.card := ud
    _ ≤ M*(M*X.card) := Nat.mul_le_mul_left _ (un.trans (xc.symm ▸ ys))
    _ = _ := by ring
  have cross : (X-t • X).card ≤ (U-U).card := by
    apply card_le_card_of_injOn (fun z => z+(t • c-e))
    · intro z hz
      obtain ⟨a,ha,_,hw,rfl⟩ := mem_sub.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_smul_finset.mp hw
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      change a - t • (c-b) + (t • c-e) ∈ U-U
      rw [show a - t • (c-b) + (t • c-e) = a-(e-t • b) by rw [smul_sub]; abel]
      exact sub_mem_sub (sub ha) (both _ hb).2
    · exact (add_left_injective _).injOn
  have many : colors (M^2) d L < X.card := by
    by_contra! h
    have := ys.trans (Nat.mul_le_mul_left M (xc ▸ h))
    change M*colors (M^2) d L + 1 ≤ n at large
    omega
  obtain ⟨g,hg,digits⟩ := scalar_collision ht (card_pos.mp (Nat.zero_le _ |>.trans_lt many))
    ((card_le_card (sub_subset_sub sub sub)).trans bound) (cross.trans bound) d L many
  obtain ⟨S,hS,maps⟩ := start_list sub (card_pos.mp (Nat.pos_of_mul_pos_left (hn.trans_le us))) ud digits
  have hB : (powerBox t d L).Nonempty := ⟨_,mem_image_of_mem _ (mem_univ (fun _ : Fin d => (⟨0,hL⟩ : Fin L)))⟩
  obtain ⟨s,u,sz⟩ := average T hn hB (fun b hb => (both b hb).1) mass
    (hS.trans (Nat.mul_le_mul_left _ un)) maps
  exact ⟨s,u,g,hg,sz⟩

end E101.Terminal.Sampler
