import Submission.Patch
import Submission.Winding

/-! # The two boundary tests for a fine patch

The radial test does not cut the mesh along a circle. Instead retract all
vertices to the disk. Clipped faces in the outer part contribute zero:
their projected colors all belong to the complementary three, and cannot
contain all three. This also handles every face straddling the circle.
-/

namespace Erdos508.Parity
open Finset

variable {δ R : ℝ} {T : Type} [Fintype T]

namespace Patch
variable (P : Patch δ R T) {p q x y : ℂ} {i j : Color}

lemma rim_norm (n : ℕ) : ‖P.rim n‖ = R := by
  rw [Mesh.rim, norm_smul, P.norm, mul_one, Real.norm_of_nonneg (by linarith [P.large])]

lemma sum_junc (g : ℂ → ℂ → F) (zero : ∀ t, ¬(P.inner t ∧ P.tri3 t) → (P.tri t).bd g = 0) :
    ∑ t, (P.tri t).bd g = ∑ t : P.J, (P.tri t.val).bd g := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun t => P.inner t ∧ P.tri3 t)]
  suffices (∑ t : {t // ¬(P.inner t ∧ P.tri3 t)}, (P.tri t.val).bd g) = 0 by rw [this,add_zero]
  exact sum_eq_zero fun t _ => zero _ t.property

noncomputable def localLine (i j : Color) (r : Set ℂ) (x y : ℂ) : F :=
  bit (P.reg x i = r ∧ P.reg y i = r) * line i j (P.f x) (P.f y)

lemma localLine_symm (i j : Color) (r : Set ℂ) (x y : ℂ) :
    P.localLine i j r x y = P.localLine i j r y x := by
  rw [localLine, localLine,and_comm, line_symm]

lemma localLine_val (r : Set ℂ) (close : ‖p‖ ≤ 60) (hp : dist p x ≤ δ) (hq : dist p y ≤ δ) :
    P.localLine i j r x y = bit (P.reg p i = r) * line i j (P.f x) (P.f y) := by
  unfold localLine
  have d : dist x y ≤ 3*δ := by linarith [dist_triangle_left x y p,P.posδ]
  by_cases h : Diagram.hit i j (P.f x) (P.f y)
  · have d' := P.posδ
    have ax : ‖x‖ ≤ 80 := by linarith [offset p x,P.small]
    have ay : ‖y‖ ≤ 80 := by linarith [offset p y,P.small]
    rcases h with h|h
    · rw [P.reg_same ax (by linarith : dist p x ≤ 3*δ) h.1,
        P.reg_same ax (by rw [dist_comm]; exact d : dist y x ≤ 3*δ) h.1, and_self]
    · rw [P.reg_same ay (by linarith : dist p y ≤ 3*δ) h.2,P.reg_same ay d h.2, and_self]
  · simp [line,h]

lemma localLine_bd (r : Set ℂ) (h : i ≠ j) (t : T) (near : P.inner t) :
    (P.tri t).bd (P.localLine i j r) =
      bit (P.reg (P.tri t).a i = r ∧ P.tri3 t ∧
        i ∈ (P.tri t).pal P.f ∧ j ∈ (P.tri t).pal P.f) := by
  have d := P.fine t
  have e : dist (P.tri t).a (P.tri t).a ≤ δ := by rw [dist_self]; exact P.posδ.le
  have u : dist (P.tri t).a (P.tri t).c ≤ δ := by rw [dist_comm]; exact d.2.2
  rw [Face.bd,P.localLine_val r near e d.1,P.localLine_val r near d.1 u,P.localLine_val r near u e,
    ← mul_add, ← mul_add,line_triangle h]
  have hh : P.tri3 t ↔ Three (P.f (P.tri t).a) (P.f (P.tri t).b) (P.f (P.tri t).c) :=
    ⟨three_of_card,Three.card⟩
  rw [hh]
  unfold Face.pal
  by_cases H : P.reg (P.tri t).a i = r <;> simp [H]

lemma link {t : P.J} (d : ‖P.pt t‖ ≤ 50) (hi : i ∈ P.data.pal t) (j : Color) (h : i ≠ j) :
    P.data.bd (fun u => P.data.cell u i = P.data.cell t i) i j = 0 := by
  let r := P.reg (P.pt t) i
  have z := P.stokes (P.localLine i j r) (P.localLine_symm i j r) (fun x => by
    rw [localLine,line_diag h,mul_zero])
  obtain ⟨q,hq,hu⟩ := P.pal_find hi
  have far {x : ℂ} (hx : 60 < ‖x‖) : P.reg x i ≠ r := by
    intro he
    have a : P.reg x i = P.reg q i := he.trans (P.reg_same (P.site' hu) (by linarith [P.posδ]) hq)
    have b := P.reg_bound hq a
    linarith [offset (P.pt t) q,offset q x,dist_comm x q,P.small]
  have zero (s : T) (hs : ¬ (P.inner s ∧ P.tri3 s)) : (P.tri s).bd (P.localLine i j r) = 0 := by
    by_cases d : P.inner s
    · rw [P.localLine_bd _ h _ d]
      exact bit_neg fun e => hs ⟨d,e.2.1⟩
    · have d1 : 60 < ‖(P.tri s).a‖ := not_le.mp d
      have ha := far d1
      have hb : P.reg (P.tri s).b i ≠ r := by
        intro he
        have a : P.reg (P.tri s).b i = P.reg q i := he.trans (P.reg_same (P.site' hu) (by linarith [P.posδ]) hq)
        have v := P.reg_bound hq a
        linarith [offset (P.pt t) q,offset q (P.tri s).a,dist_triangle_left q (P.tri s).a (P.tri s).b,
          dist_comm q (P.tri s).b, (P.fine s).1, dist_comm (P.tri s).b (P.tri s).a,P.small]
      simp [Face.bd,localLine,ha,hb]
  rw [P.sum_junc _ zero] at z
  trans (∑ u : P.J, (P.tri u.val).bd (P.localLine i j r))
  · apply sum_congr rfl
    intro u _
    rw [P.localLine_bd _ h _ u.property.1, and_iff_right u.property.2]
    rfl
  rw [z]
  apply sum_eq_zero
  intro n _
  have hn : P.reg (P.rim n) i ≠ r := far (by rw [P.rim_norm];linarith [P.large])
  change P.localLine _ _ _ (P.rim n) _ = 0
  simp [localLine,hn]

lemma outside {t : P.J} (h : 1 - 4*δ ≤ dist (P.pt t) x)
    (h' : dist (P.pt t) x ≤ 1) : P.f x ∉ P.pal t := by
  intro hx
  obtain ⟨y,hy,d⟩ := P.pal_find hx
  apply P.apart (P.site' d) _ _ hy
  · linarith [P.posδ,dist_triangle_left y x (P.pt t)]
  · linarith [P.posδ,dist_triangle (P.pt t) y x]

lemma clip_line_bd (t : P.J) (h : i ≠ j) (s : T) :
    (P.tri s).bd (fun x y => line i j (P.f (clip (P.pt t) x)) (P.f (clip (P.pt t) y))) =
      bit (dist (P.pt t) (P.tri s).a ≤ 1 ∧ P.tri3 s ∧
        i ∈ (P.tri s).pal P.f ∧ j ∈ (P.tri s).pal P.f) := by
  have d := P.fine s
  have hc : dist (P.tri s).a (P.tri s).c ≤ δ := by rw [dist_comm]; exact d.2.2
  have ha : dist (P.tri s).a (P.tri s).a ≤ δ := by rw [dist_self]; exact P.posδ.le
  have hh : P.tri3 s ↔ Three (P.f (P.tri s).a) (P.f (P.tri s).b) (P.f (P.tri s).c) :=
    ⟨three_of_card,Three.card⟩
  change _ + _ + line .. = _
  simp only [line_triangle h]
  by_cases e : dist (P.pt t) (P.tri s).a ≤ 1 - δ
  · have sa (x : ℂ) (hx : dist (P.tri s).a x ≤ δ) : clip (P.pt t) x = x :=
      clip_inside (by linarith [dist_triangle (P.pt t) (P.tri s).a x])
    rw [sa _ ha,sa _ d.1,sa _ hc, hh, and_iff_right (show dist (P.pt t) (P.tri s).a ≤ 1 by
      linarith [P.posδ])]
    rfl
  · have hs := P.posδ
    have a (x : ℂ) (hx : dist (P.tri s).a x ≤ δ) : P.f (clip (P.pt t) x) ∉ P.pal t := by
      by_cases b : dist (P.pt t) x ≤ 1
      · rw [clip_inside b]
        exact P.outside (by linarith [dist_triangle_right (P.pt t) (P.tri s).a x]) b
      · have := clip_unit (le_of_not_ge b)
        exact P.outside (by linarith) this.le
    have b : dist (P.pt t) (clip (P.pt t) (P.tri s).a) ≤ 2 := by
      rcases le_total (dist (P.pt t) (P.tri s).a) 1 with u|u
      · rw [clip_inside u]; linarith
      · rw [clip_unit u]; norm_num
    have c (x : ℂ) (hx : dist (P.tri s).a x ≤ δ) :
        dist (clip (P.pt t) (P.tri s).a) (clip (P.pt t) x) ≤ 2*δ :=
      le_trans (clip_lip _ _ _) (by linarith)
    rw [bit_neg (fun hn => P.clash b (c _ ha) (c _ d.1) (c _ hc) hn.1
          (disjoint_insert_right.mpr ⟨a _ ha,disjoint_insert_right.mpr ⟨a _ d.1,
            disjoint_singleton_right.mpr (a _ hc)⟩⟩)), bit_neg]
    rintro ⟨hd,ht,-⟩
    have sa (x : ℂ) (hx : dist (P.tri s).a x ≤ δ) : P.f x ∉ P.pal t := by
      intro hm
      obtain ⟨y,hy,dy⟩ := P.pal_find hm
      apply P.apart (P.site' dy) _ _ hy
      · have z := dist_triangle4_right y x (P.pt t) (P.tri s).a
        rw [dist_comm y (P.pt t),dist_comm x (P.tri s).a] at z
        linarith
      · linarith [dist_triangle4_right (P.pt t) (P.tri s).a y x]
    apply P.clash (le_trans hd (by norm_num)) (by linarith : dist (P.tri s).a (P.tri s).a ≤ 2*δ)
      (by linarith [d.1]) (by linarith) (hh.mp ht)
    exact disjoint_insert_right.mpr ⟨sa _ ha,disjoint_insert_right.mpr ⟨sa _ d.1,
      disjoint_singleton_right.mpr (sa _ hc)⟩⟩

lemma sample_ne (t : P.J) (ht : ‖P.pt t‖ ≤ 50) {r s : ℕ}
    (d₁ : 1-δ ≤ dist (P.u r) (P.u s)) (d₂ : dist (P.u r) (P.u s) ≤ 1+δ) :
    P.f (clip (P.pt t) (P.rim r)) ≠ P.f (clip (P.pt t) (P.rim s)) := by
  have a (n : ℕ) : dist (clip (P.pt t) (P.rim n)) (P.pt t + P.u n) ≤ δ :=
    clip_far ht (P.norm n) P.large P.wide
  apply P.apart
  · have v := norm_add_le (P.pt t) (P.u r)
    rw [P.norm] at v
    linarith [a r,P.small,offset (P.pt t + P.u r) (clip (P.pt t) (P.rim r)),
      dist_comm (P.pt t + P.u r) (clip (P.pt t) (P.rim r))]
  · have z := dist_triangle4_right (clip (P.pt t) (P.rim r)) (clip (P.pt t) (P.rim s))
      (P.pt t + P.u r) (P.pt t + P.u s)
    rw [dist_add_left] at z
    linarith [P.posδ,a r,a s]
  · have z := dist_triangle4_right (P.pt t + P.u r) (P.pt t + P.u s)
      (clip (P.pt t) (P.rim r)) (clip (P.pt t) (P.rim s))
    rw [dist_add_left,dist_comm (P.pt t + P.u r) (clip _ _),
      dist_comm (P.pt t + P.u s) (clip _ _)] at z
    linarith [P.posδ,a r,a s]

lemma complement_trace {m : ℕ} {A : Finset Color} (ha : A.card = 3)
    (hm : 0 < m) (w : ℕ → Color) (hw : ∀ n, w n ∉ A)
    (period : ∀ n, w (n+6*m) = w n) (sep : ∀ n, w n ≠ w (n+m))
    (forward : ∀ n, w n ≠ w (n+m+1)) (backward : ∀ n, w (n+1) ≠ w (n+m))
    (i j : Color) (h : i ≠ j) :
    ∑ n ∈ range (6*m), line i j (w n) (w (n+1)) = bit (i ∉ A ∧ j ∉ A) := by
  by_cases e : i ∉ A ∧ j ∉ A
  · let C := {i // i ∉ A}
    have hc : Fintype.card C = 3 := by
      have hb : #(univ \ A) = 3 := by rw [card_sdiff_of_subset (subset_univ _),ha]; decide
      simp only [C, ← hb, Fintype.card_subtype, sdiff_eq_filter]
    let q : C ≃ Fin 3 := Fintype.equivFinOfCardEq hc
    let a := q ⟨i,e.1⟩
    let b := q ⟨j,e.2⟩
    let v (n : ℕ) := q ⟨w n,hw n⟩
    have ne (x y : ℕ) (u : w x ≠ w y) : v x ≠ v y := fun he => u (congrArg Subtype.val (q.injective he))
    have per (n : ℕ) : v (n+6*m) = v n := congrArg q (Subtype.ext (period n))
    rw [bit_pos e,← winding hm v per (fun n => ne _ _ (sep n)) (fun n => ne _ _ (forward n))
      (fun n => ne _ _ (backward n)) a b (fun he => h (congrArg Subtype.val (q.injective he)))]
    apply sum_congr rfl
    intro n _
    have za (m : ℕ) : v m = a ↔ w m = i :=
      ⟨fun h => congrArg Subtype.val (q.injective h),fun h => congrArg q (Subtype.ext h)⟩
    have zb (m : ℕ) : v m = b ↔ w m = j :=
      ⟨fun h => congrArg Subtype.val (q.injective h),fun h => congrArg q (Subtype.ext h)⟩
    simp only [line, bit, Diagram.hit,za,zb]
    by_cases eq : (w n = i ∧ w (n+1) = j) ∨ (w n = j ∧ w (n+1) = i) <;> simp [eq]
  rw [bit_neg e]
  refine sum_eq_zero fun n _ => bit_neg ?_
  have e₁ := hw n
  have e₂ := hw (n+1)
  grind only [Diagram.hit]

lemma disk {t : P.J} (ht : ‖P.pt t‖ ≤ 50) (i j : Color) (h : i ≠ j) :
    P.data.bd (P.data.near t) i j = bit (i ∉ P.data.pal t ∧ j ∉ P.data.pal t) := by
  let g (x y : ℂ) := line i j (P.f (clip (P.pt t) x)) (P.f (clip (P.pt t) y))
  have z := P.stokes g (fun _ _ => line_symm ..) (fun _ => line_diag h _)
  have zero (s : T) (hs : ¬ (P.inner s ∧ P.tri3 s)) : (P.tri s).bd g = 0 := by
    dsimp only [g]
    rw [P.clip_line_bd _ h]
    refine bit_neg fun e => hs ⟨?_,e.2.1⟩
    change ‖(P.tri s).a‖ ≤ 60
    linarith [e.1,offset (P.pt t) (P.tri s).a]
  rw [P.sum_junc _ zero] at z
  trans (∑ u : P.J, (P.tri u.val).bd g)
  · apply sum_congr rfl
    intro u _
    dsimp only [g]
    rw [P.clip_line_bd _ h, and_iff_right u.property.2]
    rfl
  rw [z]
  apply complement_trace t.property.2 P.pos (fun n => P.f (clip (P.pt t) (P.rim n))) _ _ _ _ _ i j h
  · intro n
    have a := norm_le_insert' (u := P.rim n) (v := P.pt t)
    rw [← dist_eq_norm,dist_comm,P.rim_norm] at a
    have b := clip_unit (show 1 ≤ dist (P.pt t) (P.rim n) by linarith [P.large])
    exact P.outside (by linarith [P.posδ]) b.le
  · intro n
    simp [Mesh.rim,P.periodic]
  · intro n
    apply P.sample_ne t ht <;> linarith [P.posδ,P.chord n]
  · intro n
    apply P.sample_ne t ht
    · linarith [P.step (n+P.m),P.chord n,dist_triangle_right (P.u n) (P.u (n+P.m)) (P.u (n+P.m+1))]
    · linarith [P.step (n+P.m),P.chord n,dist_triangle (P.u n) (P.u (n+P.m)) (P.u (n+P.m+1))]
  · intro n
    apply P.sample_ne t ht
    · linarith [P.step n,P.chord n,dist_triangle (P.u n) (P.u (n+1)) (P.u (n+P.m))]
    · linarith [P.step n,P.chord n,dist_triangle_left (P.u (n+1)) (P.u (n+P.m)) (P.u n)]

theorem well {t : P.J} (ht : ‖P.pt t‖ ≤ 50) : P.data.Well t :=
  ⟨fun {_} => P.link ht,P.disk ht,P.noclash⟩

end Patch
end Erdos508.Parity
