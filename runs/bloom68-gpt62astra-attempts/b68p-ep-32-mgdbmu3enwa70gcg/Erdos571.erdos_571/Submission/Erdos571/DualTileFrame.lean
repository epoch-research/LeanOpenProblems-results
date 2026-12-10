import Submission.Erdos571.DualAPI

/-! Maps of the two-sorted frames, simplicity of subdivision, and the exact
frame of a tile power. All edge maps keep the false-to-true orientation. -/
namespace E571Work.Dual
open Function
noncomputable section
variable {U E U' E' V M : Type} {F : Frame U E} {F' : Frame U' E'}

structure FrameMap (F : Frame U E) (F' : Frame U' E') where
  v : U → U'
  e : E → E'
  side : ∀ x, F'.side (v x) = F.side x
  src : ∀ i, v (F.src i) = F'.src (e i)
  dst : ∀ i, v (F.dst i) = F'.dst (e i)

lemma FrameMap.robust (m : FrameMap F F') (hv : Injective m.v) (he : Injective m.e)
    {δ : ℝ} (h : Robust F' δ) : Robust F δ := by
  intro b B; obtain ⟨C,hC,force⟩ := h b B
  refine ⟨C,hC,fun H hb hd ↦ ?_⟩
  obtain ⟨f,hf,hcol,hadj,hpair⟩ := force H hb hd
  exact ⟨f ∘ m.v,hf.comp hv,fun x ↦ (hcol _).trans (m.side x),
    fun i ↦ by simpa only [comp_apply,m.src,m.dst] using hadj (m.e i),
    fun i j hij ↦ by simpa only [comp_apply,m.src,m.dst] using hpair (he.ne hij)⟩

namespace FrameMap
variable (m : FrameMap F F') (s : ℕ)

def dv : DV U E s → DV U' E' s := Sum.map (Sum.map m.v id) (Prod.map m.e id)
def de : DE U E s → DE U' E' s := Sum.map m.v (Prod.map m.e id)

lemma dv_side (x) : sideD F' s (m.dv s x) = sideD F s x := by
  rcases x with (u|b)|⟨i,j⟩ <;> simp [dv,sideD,m.side]

lemma dv_pos (i j) : m.dv s (atPos F s i j) = atPos F' s (m.e i) j := by
  unfold atPos; split_ifs <;> simp [dv,m.src,m.dst]

lemma dv_ends (i) : Prod.map (m.dv s) (m.dv s) (endsD F s i) = endsD F' s (m.de s i) := by
  rcases i with u|⟨e,i⟩
  · simp [endsD,de,dv,m.side]
  · exact Prod.ext (m.dv_pos s ..) (m.dv_pos s ..)

def lift : FrameMap (dual F s) (dual F' s) where
  v := m.dv s
  e := m.de s
  side := m.dv_side s
  src i := by simp only [dual,← m.dv_ends,Prod.map_fst,Prod.map_snd,m.dv_side]; split <;> rfl
  dst i := by simp only [dual,← m.dv_ends,Prod.map_fst,Prod.map_snd,m.dv_side]; split <;> rfl
end FrameMap

/-- The position on a central path is readable even at an old shared endpoint. -/
private def level (F : Frame U E) (s : ℕ) : DV U E s → ℕ
  | .inl (.inl u) => if F.side u then s+1 else 0
  | .inl (.inr _) => s+2
  | .inr (_,i) => i.val+1

private lemma level_pos (e : E) (s : ℕ) (i : Fin (s+2)) :
    level F s (atPos F s e i) = i.val := by
  unfold atPos; split_ifs with h h <;> simp [level,F.src_side,F.dst_side] <;> omega

private lemma segment_inj (hsimple : Injective (fun e ↦ (F.src e,F.dst e))) (s : ℕ) :
    Injective (fun p : E × Fin (s+1) ↦ s(atPos F s p.1 p.2.castSucc, atPos F s p.1 p.2.succ)) := by
  rintro ⟨e,i⟩ ⟨d,j⟩ h
  rcases Sym2.eq_iff.mp h with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ <;>
    have a := congrArg (level F s) h₀ <;> have b := congrArg (level F s) h₁ <;>
    simp only [level_pos,Fin.val_castSucc,Fin.val_succ] at a b
  · obtain rfl := Fin.ext a
    refine Prod.ext ?_ rfl
    by_cases h0 : i.val = 0 <;> by_cases hL : i.val+1 = s+1
    · apply hsimple; apply Prod.ext
      · simpa [atPos,h0] using h₀
      · simpa [atPos,hL] using h₁
    · simpa [atPos,show i.val ≠ s by omega] using h₁
    all_goals
      have hn : i.val ≠ s+1 := Nat.ne_of_lt i.isLt
      simpa [atPos,h0,hn] using h₀
  · omega

/-- Distinct edge slots remain distinct unordered edges in the full dual. -/
lemma dual_ends_injective (hsimple : Injective (fun e ↦ (F.src e,F.dst e))) (s : ℕ) :
    Injective (fun j ↦ s((endsD F s j).1,(endsD F s j).2)) := by
  rintro (u|⟨e,i⟩) (v|⟨d,j⟩) h
  · rcases Sym2.eq_iff.mp h with ⟨_,h₂⟩|⟨h₁,_⟩
    · simpa [endsD] using h₂
    · simp [endsD] at h₁
  · rcases Sym2.eq_iff.mp h with ⟨hp,_⟩|⟨hp,_⟩ <;>
      have := congrArg (level F s) hp <;> simp only [endsD,level_pos,Fin.val_succ,Fin.val_castSucc] at this <;> change s+2 = _ at this <;> omega
  · rcases Sym2.eq_iff.mp h.symm with ⟨hp,_⟩|⟨hp,_⟩ <;>
      have := congrArg (level F s) hp <;> simp only [endsD,level_pos,Fin.val_succ,Fin.val_castSucc] at this <;> change s+2 = _ at this <;> omega
  · exact congrArg Sum.inr (segment_inj hsimple s (a₁ := (e,i)) (a₂ := (d,j)) h)

end
end E571Work.Dual

namespace E571Work.Tile
open E571Work.Dual
variable {a c r t : ℕ}

def roleFrame (P : Tile a c r) : Frame (Role a r) (Fin (a+c)) :=
  ⟨P.tag,P.left,P.right,P.tag_left,P.tag_right⟩

def powerFrame (P : Tile a c r) (t : ℕ) : Frame (Slots t a r) (Fin t × Fin (a+c)) where
  side := P.tag ∘ role
  src z := slot z.1 (P.left z.2)
  dst z := slot z.1 (P.right z.2)
  src_side z := by simp [P.tag_left]
  dst_side z := by simp [P.tag_right]

def petal (P : Tile a c r) (j : Fin t) : FrameMap P.roleFrame (P.powerFrame t) :=
  ⟨slot j, (j,·), fun x ↦ by simp [powerFrame,roleFrame], fun _ ↦ rfl, fun _ ↦ rfl⟩

end E571Work.Tile
