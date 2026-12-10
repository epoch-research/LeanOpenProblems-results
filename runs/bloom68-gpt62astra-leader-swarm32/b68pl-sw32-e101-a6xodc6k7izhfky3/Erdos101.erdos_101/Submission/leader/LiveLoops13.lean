import Submission.GainWords13
import Submission.CoreQuads16


set_option linter.unusedSectionVars false
namespace Erdos101.GainWords13.Motifs
open FourLift CurveChange13 LiftData12 Filter Finset
open scoped Classical
variable {E L J:Type*} [Field E] [CharZero E] {e:E→+*ℝ} {p:L→Fin 3→E} [Fintype J]
  {κ ρ Z:ℕ→Type*} [∀ n,Fintype (κ n)] [∀ n,Fintype (ρ n)] [∀ n,Fintype (Z n)]
  [∀ n,DecidableEq (κ n)] [∀ n,DecidableEq (ρ n)]
  {D:LiftData12 p κ ρ} {T:Test e} (A:Motifs D J Z)

noncomputable def live {n:ℕ} (S:Finset (ρ n)) : Finset (Z n) :=
  univ.filter (fun z=>∀i,(A.path n z).host i∈S)

@[simp] theorem mem_live {n:ℕ} {S:Finset (ρ n)} {z:Z n} : z∈A.live S ↔ ∀i,(A.path n z).host i∈S := by
  simp [live]

private theorem users_bound (n:ℕ) (b:ρ n) : ∀ dp:DecidablePred (fun z:Z n=>∃i,(A.path n z).host i=b),
    (@filter (Z n) (fun z=>∃i,(A.path n z).host i=b) dp univ).card ≤ A.m := by
  intro dp
  have h:=A.congestion n b
  let d0 : DecidablePred (fun z:Z n=>∃i,(A.path n z).host i=b) :=
    fun z=>@Fintype.decidableExistsFintype J (fun i=>(A.path n z).host i=b) (fun i=>Classical.propDecidable _) _
  rw [Subsingleton.elim dp d0]; exact h

theorem spoiled {n:ℕ} (S:Finset (ρ n)) : (univ\A.live S).card ≤ (univ\S).card*A.m := by
  let use (z:Z n) (b:ρ n) := ∃i,(A.path n z).host i=b
  have : (univ\A.live S).card*1 ≤ (univ\S).card*A.m := by
    apply card_mul_le_card_mul use
    · intro z hz
      have bad := (mem_sdiff.mp hz).2
      simp only [mem_live,not_forall] at bad
      obtain ⟨i,hi⟩ := bad
      exact card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hi⟩,i,rfl⟩⟩
    · intro b hb
      apply le_trans _ (A.users_bound n b (fun z=>show Decidable (use z b) from Classical.propDecidable _))
      exact card_le_card (fun z hz=> by simpa only [Finset.mem_filter,mem_univ,true_and] using (mem_filter.mp hz).2)
  simpa using this


theorem positional {n:ℕ} (S:Finset (ρ n)) (b:ρ n) :
    (univ.filter (fun t : Σ _w:A.live S,J => (A.path n t.1.val).host t.2=b)).card ≤ A.m*Fintype.card J := by
  let users := univ.filter (fun z : Z n=>∃i,(A.path n z).host i=b)
  have h : (univ.filter (fun t : Σ _w:A.live S,J => (A.path n t.1.val).host t.2=b)).card ≤
      (users ×ˢ (univ:Finset J)).card := by
    apply card_le_card_of_injOn (fun t:Σ _w:A.live S,J => (t.1.val,t.2))
    · intro t ht
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,t.2,(mem_filter.mp ht).2⟩,mem_univ _⟩
    · rintro ⟨⟨z,hz⟩,i⟩ _ ⟨⟨z',hz'⟩,i'⟩ _ he
      have hz0 : z=z' := congrArg Prod.fst he
      have hi : i=i' := congrArg Prod.snd he
      subst z'; subst i'; rfl
  rw [card_product,card_univ] at h
  exact h.trans (Nat.mul_le_mul_right _ (A.users_bound n b _))


theorem live_many [Nonempty L] (R:D.Stages T) : ∀ᶠ j in atTop,
    FFEnd9.cap (R.core j).V ≤ (2*A.rounds)*Fintype.card (A.live (R.core j).E) := by
  filter_upwards [eventually_ge_atTop (2*A.rounds*A.m), R.size_tends.eventually_ge_atTop 1] with j hj hs
  let n:=R.t j
  let N:=Fintype.card (κ n)
  let k:=D.level n
  let C:=R.core j
  let P:=univ\C.E
  let U:=A.live C.E
  obtain ⟨z,hz⟩ := card_pos.mp hs
  let _ : Nonempty (κ (R.t j)) := ⟨z⟩
  have kn : k≤N := (R.card_lower j).trans (card_le_univ _)
  have kp : 0<(k:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0<n+2) (D.growth n))
  have loss : (P.card:ℝ)/(k:ℝ)^2 ≤ ((j:ℝ)+1)⁻¹ := R.loss j
  have H := (div_le_iff₀ (show (0:ℝ)<(k:ℝ)^2 by positivity)).mp loss
  have hjp : (0:ℝ)<j+1 := by positivity
  have HH : ((j:ℝ)+1)*(P.card:ℝ) ≤ (k:ℝ)^2 := by
    calc _ ≤ ((j:ℝ)+1)*(((j:ℝ)+1)⁻¹*(k:ℝ)^2) := mul_le_mul_of_nonneg_left H hjp.le
         _ = _ := by rw [←mul_assoc,mul_inv_cancel₀ hjp.ne',one_mul]
  have h : (j+1)*P.card ≤ k^2 := by exact_mod_cast HH
  have low : 2*A.rounds*A.m*P.card ≤ N^2 :=
    ((Nat.mul_le_mul_right _ (hj.trans (Nat.le_succ _))).trans h).trans (Nat.pow_le_pow_left kn _)
  have hbad : (univ\U).card ≤ P.card*A.m := A.spoiled _
  have bad : 2*(A.rounds*(univ\U).card) ≤ N^2 := by
    calc _ ≤ 2*(A.rounds*(P.card*A.m)) := by gcongr
         _ = 2*A.rounds*A.m*P.card := by ring
         _ ≤ _ := low
  have hcards := card_sdiff_add_card_eq_card (subset_univ U)
  rw [card_univ] at hcards
  have total : N^2 ≤ A.rounds*(univ\U).card+A.rounds*U.card := by
    rw [←Nat.mul_add,hcards]; exact A.cover_square n
  rw [FFEnd9.cap,Fintype.card_coe,Fintype.card_coe]
  change C.V.card^2 ≤ _
  calc _ ≤ N^2 := Nat.pow_le_pow_left (card_le_univ C.V) _
       _ ≤ 2*(A.rounds*U.card) := by omega
       _ = _ := by rw [mul_assoc]

variable {n k:ℕ} (C:(D.testedWeb T n).Core k)

noncomputable def arrow (z:A.live C.E) (i:J) : Arrows9.Edge C.E :=
  (⟨(A.path n z.val).host i,(A.mem_live.mp z.property) i⟩,(A.path n z.val).orient i,false)

theorem arrow_closed (z:A.live C.E) (i:J) :
    (C.quads (D.tested_actual T n)).tgt (A.arrow C z i)=(C.quads (D.tested_actual T n)).src (A.arrow C z (A.next i)) := by
  apply Subtype.ext
  change D.slot n ((A.path n z.val).host i) ((A.path n z.val).orient i 1) =
    D.slot n ((A.path n z.val).host (A.next i)) ((A.path n z.val).orient (A.next i) 0)
  rw [Word.second, Word.first]; exact A.closed _ _ _

theorem arrow_trans (z:A.live C.E) : Transcendental T.k (∏i,(C.quads (D.tested_actual T n)).gain (A.arrow C z i)) := by
  let w:=A.path n z.val
  let W:=D.original n
  have he : ∀i, W.a (w.host i) (w.orient i) = w.ratio (D.slot n) (fun x=>p (D.name n x) 0) i :=
    fun i=>w.affine_gain W _ (D.actual n) (fun _=>D.affine _) i (A.sep n z.val i)
  change Transcendental T.k (∏i,T.φ (W.a (w.host i) (w.orient i)))
  simp_rw [he]; rw [←map_prod]
  exact T.nonconstant _ (A.trans n z.val)

theorem arrow_load (b:C.E) : (univ.filter (fun t:Σ _w:A.live C.E,J=>(A.arrow C t.1 t.2).1=b)).card ≤
    A.m*Fintype.card J := by
  apply le_trans _ (A.positional C.E b.val)
  exact card_le_card (fun z hz=>mem_filter.mpr ⟨mem_univ _,congrArg Subtype.val (mem_filter.mp hz).2⟩)


noncomputable def loops {d:ℕ} (U:C.H.Space ≃ₗ[T.F] (Fin d→T.F))
    (hm:FFEnd9.cap C.V ≤ (2*A.rounds)*Fintype.card (A.live C.E)) :
    FFEnd9.Loops (k:=T.k) ((C.quads (D.tested_actual T n)).arrows U) (A.live C.E) (fun _=>J) (2*A.rounds) (A.m*Fintype.card J) :=
  (C.quads (D.tested_actual T n)).loops U (A.arrow C) (fun _=>A.next) (A.arrow_closed C) (A.arrow_trans C) (A.arrow_load C) hm

end Erdos101.GainWords13.Motifs


