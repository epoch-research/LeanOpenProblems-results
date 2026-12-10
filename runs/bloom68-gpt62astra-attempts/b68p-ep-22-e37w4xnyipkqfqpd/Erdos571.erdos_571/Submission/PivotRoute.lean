import Submission.PivotGreedy
import Submission.PivotDensity
/-! Routing through one pivot. Each tree edge is a single host edge. -/
namespace E571.Route
open Function Finset SimpleGraph E571.Route.Seq
noncomputable section
variable {W : Type}

theorem route_of_traces (H : Shape) (m : ℕ) (G : SimpleGraph W) (f : SV H m ↪ W)
    (hh : ∀ v, G.Adj (f (.inl (H.side v))) (f (.inr (.inl v)))) (q : H.E → Seq W (m+1))
    (hq : ∀ e, Walk G (q e))
    (he : ∀ e, endpoints (q e) = (f (.inr (.inl (H.src e))),f (.inr (.inl (H.dst e)))))
    (hi : ∀ e (i : Fin m), get (q e) (i.val+1) = f (.inr (.inr (e,i)))) : Routed H m G := by
  refine ⟨f,hh,?_⟩
  have eval (e : H.E) (i : Fin (m+2)) : f (vertexAt e i) = q e i := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [vertexAt,chain,endpoints,Seq.get] using (congrArg Prod.fst (he e)).symm
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · unfold vertexAt chain
        rw [Fin.cases_succ,Fin.lastCases_last]
        exact (congrArg Prod.snd (he e)).symm.trans (congrArg (q e) (Fin.ext (by simp [Seq.get])))
      · rw [vertexAt,chain,Fin.cases_succ,Fin.lastCases_castSucc]
        exact (hi e i).symm.trans (congrArg (q e) (Fin.ext (by simp)))
  intro e i; rw [eval,eval]; convert hq e i.val i.isLt using 1 <;> apply congrArg (q e) <;> apply Fin.ext <;> simp [Seq.get] <;> omega

abbrev TreeRole (H : Shape) (r : ℕ) := Unit ⊕ H.V ⊕ H.E × Fin r
abbrev BaseRole (H : Shape) := Unit ⊕ H.V
abbrev BigRole (H : Shape) (b r : ℕ) := BaseRole H ⊕ TreeRole H r ⊕ H.E × Fin b

def arm (H : Shape) (r : ℕ) (e : H.E) (n : ℕ) (hn : n ≤ r) : TreeRole H r :=
  if h : n = 0 then .inr (.inl (H.dst e)) else .inr (.inr (e,⟨n-1,by omega⟩))

def depth {H : Shape} {r : ℕ} : TreeRole H r → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (_,i)) => i.val+2

def parent {H : Shape} {r : ℕ} : TreeRole H r → TreeRole H r
  | .inl u => .inl u
  | .inr (.inl _) => .inl ()
  | .inr (.inr (e,i)) => arm H r e i.val (by omega)

@[simp] theorem arm_depth (H : Shape) (r : ℕ) (e : H.E) (n) (hn : n ≤ r) :
    depth (arm H r e n hn) = n+1 := by unfold arm; split <;> simp_all [depth] <;> omega
@[simp] theorem arm_parent (H : Shape) (r : ℕ) (e : H.E) (n) (hn : n+1 ≤ r) :
    parent (arm H r e (n+1) hn) = arm H r e n (by omega) := by simp [arm,parent]

def tag (H : Shape) (b r : ℕ) : SV H (b+r) → BigRole H b r
  | .inl false => .inl (.inl ())
  | .inl true => .inr (.inl (.inl ()))
  | .inr (.inl v) => if H.side v then .inr (.inl (.inr (.inl v))) else .inl (.inr v)
  | .inr (.inr (e,i)) => if h : i.val < b then .inr (.inr (e,⟨i.val,h⟩))
      else .inr (.inl (.inr (.inr (e,⟨b+r-1-i.val,by omega⟩))))

lemma tag_inj (H : Shape) (b r : ℕ) : Injective (tag H b r) := by
  let back : BigRole H b r → SV H (b+r)
    | .inl (.inl _) => .inl false
    | .inl (.inr v) => .inr (.inl v)
    | .inr (.inl (.inl _)) => .inl true
    | .inr (.inl (.inr (.inl v))) => .inr (.inl v)
    | .inr (.inl (.inr (.inr (e,i)))) => .inr (.inr (e,⟨b+r-1-i.val,by omega⟩))
    | .inr (.inr (e,i)) => .inr (.inr (e,⟨i.val,by omega⟩))
  apply LeftInverse.injective (g := back)
  rintro ((_|_)|v|⟨e,i⟩)
  · rfl
  · rfl
  · change back (if H.side v then _ else _) = _; split <;> rfl
  · by_cases hh : i.val < b
    · simp [tag,hh,back]
    · simp [tag,hh,back,Fin.ext_iff]; omega

def greedyM (H : Shape) (m : ℕ) := 10 + 2*Fintype.card H.V + (m+1)*Fintype.card H.E

/-- Tuple and last-edge core suffice for the routed copy itself. -/
theorem pivot_route (H : Shape) (b r : ℕ) (G : SimpleGraph W) [DecidableRel G.Adj]
    (w : W) (U B S : Finset W) (hU : Fintype.card H.V ≤ U.card)
    (hu : ∀ x ∈ U, G.Adj w x) (hB : B.Nonempty) (hS : S.Nonempty)
    (hBS : ∀ x ∈ B, greedyM H (b+r) ≤ (above G.Adj S x).card)
    (hSB : ∀ y ∈ S, greedyM H (b+r) ≤ (below G.Adj B y).card)
    (hF : ∀ x ∈ U, ∀ y ∈ S, Flexible G (b+1) (greedyM H (b+r)) x y) : Routed H (b+r) G := by
  classical
  letI : Nonempty W := ⟨w⟩
  obtain ⟨xu⟩ : Nonempty (H.V ↪ U) := Embedding.nonempty_of_card_le (by simpa using hU)
  let X (v : H.V) : W := xu v
  let u : BaseRole H → W := Sum.elim (fun _ => w) X
  have huI : Injective u := sum_inj (fun _ _ _ => Subsingleton.elim ..) (Subtype.val_injective.comp xu.injective)
    (fun _ v => (hu _ (xu v).property).ne)
  let F := univ.image u
  let V (n : ℕ) := if n%2=(r+1)%2 then S else B
  have hfcard : F.card ≤ 1+Fintype.card H.V := card_image_le.trans (by simp [BaseRole])
  have htc : Fintype.card (TreeRole H r) = 1+Fintype.card H.V + Fintype.card H.E*r := by simp [TreeRole]; omega
  have hsm : F.card + Fintype.card (TreeRole H r) < greedyM H (b+r) := by rw [htc]; unfold greedyM; nlinarith
  have hl (n : ℕ) : greedyM H (b+r) ≤ (V n).card := by
    dsimp [V]; split
    · obtain ⟨x,hx⟩ := hB; exact (hBS _ hx).trans (card_le_card (fun _ hh => (mem_above.mp hh).1))
    · obtain ⟨y,hy⟩ := hS; exact (hSB _ hy).trans (card_le_card (fun _ hh => (mem_below.mp hh).1))
  have hp (i : TreeRole H r) : depth i ≠ 0 → depth (parent i)+1 = depth i := by
    rcases i with _|_|⟨e,i⟩
    · simp [depth]
    · simp [parent,depth]
    · intro _; change depth (arm H r e i.val (by omega)) + 1 = i.val+2; rw [arm_depth]
  obtain ⟨t,ht,htp⟩ := forest (I := TreeRole H r) G depth parent hp V F (hsm.trans_le (hl 0)) (by
    intro n x hx; apply hsm.trans_le; dsimp [V] at hx ⊢
    split at hx <;> rename_i hh
    · rw [if_neg (by omega)]
      apply (hSB x hx).trans_eq; congr 1; ext z; simp [adj_comm]
    · rw [if_pos (by omega)]; apply (hBS x hx).trans_eq; congr 1; ext z; simp)
  let F' := F ∪ univ.image t
  have hf' : F'.card + Fintype.card H.E * Fintype.card (Fin b) ≤ greedyM H (b+r) := by
    have h1 := (card_union_le F (univ.image t)).trans (Nat.add_le_add_left (card_image_le.trans (by rw [card_univ])) _)
    rw [htc] at h1; dsimp [F']; rw [Fintype.card_fin]; dsimp [greedyM]; nlinarith
  let y (e : H.E) := t (arm H r e r le_rfl)
  have hys (e : H.E) : y e ∈ S := by simpa [y,V] using (ht (arm H r e r le_rfl)).1
  let foot (p : Seq W (b+1)) (i : Fin b) := get p (i.val+1)
  let Q (e : H.E) (p : Seq W (b+1)) := Walk G p ∧ endpoints p = (X (H.src e),y e)
  obtain ⟨p,hpQ,hpI,hpF⟩ := pack Q foot F' (by
    intro e D hD
    obtain ⟨p,hw,hi,he,hm⟩ := hF _ (xu (H.src e)).property _ (hys e) D (hD.trans hf')
    refine ⟨p,⟨hw,he⟩,?_,fun i => hm _ (by omega) (by omega)⟩
    intro i j hh; apply Fin.ext
    have heq := congrArg Fin.val (hi hh); simp [Seq.get,show i.val+1 ≤ b+1 by omega,show j.val+1 ≤ b+1 by omega] at heq; omega)
  let mid (z : H.E × Fin b) := foot (p z.1) z.2
  let big : BigRole H b r → W := Sum.elim u (Sum.elim t mid)
  have hbig : Injective big := by
    apply sum_inj huI (sum_inj t.injective hpI (fun i z he => hpF z.1 z.2 (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,he⟩))))
    rintro i (a|z) he
    · exact (ht a).2 (mem_image.mpr ⟨i,mem_univ _,he⟩)
    · exact hpF z.1 z.2 (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,he⟩))
  let f : SV H (b+r) ↪ W := ⟨big ∘ tag H b r,hbig.comp (tag_inj H b r)⟩
  let q (e : H.E) : Seq W (b+r+1) := fun i => if h : i.val ≤ b+1 then get (p e) i.val else t (arm H r e (b+r+1-i.val) (by omega))
  have qL e i (hi : i ≤ b+1) : get (q e) i = get (p e) i := by simp [Seq.get,q,Nat.min_eq_left hi,Nat.min_eq_left (show i ≤ b+r+1 by omega),hi]
  have qR e i (hi : b+1 ≤ i) (hb : i ≤ b+r+1) : get (q e) i = t (arm H r e (b+r+1-i) (by omega)) := by
    by_cases hh : i ≤ b+1
    · rw [qL _ _ hh]; have : i = b+1 := by omega
      subst i; simpa [show b+r+1-(b+1)=r by omega,y,endpoints] using congrArg Prod.snd (hpQ e).2
    · simp [Seq.get,q,Nat.min_eq_left hb,hh]
  apply route_of_traces H (b+r) G f _ q
  · intro e i hi; by_cases hh : i < b+1
    · rw [qL _ _ hh.le,qL _ _ (by omega)]; exact (hpQ e).1 i hh
    · rw [qR _ _ (by omega) hi.le,qR _ _ (by omega) (by omega)]
      let n := b+r+1-(i+1)
      have hn : n+1 ≤ r := by dsimp [n]; omega
      have had := htp (arm H r e (n+1) hn) (by simp)
      rw [arm_parent] at had
      convert had.symm using 1; congr 2 <;> dsimp [n] <;> omega
  · intro e; apply Prod.ext
    · change get (q e) 0 = _; rw [qL _ _ (by omega)]
      simpa [f,big,tag,u,endpoints] using congrArg Prod.fst (hpQ e).2
    · change get (q e) (b+r+1) = _; rw [qR _ _ (by omega) le_rfl]; simp [arm,f,big,tag]
  · intro e i; by_cases hh : i.val < b
    · rw [qL _ _ (by omega)]; simp [f,big,tag,hh,mid,foot]
    · rw [qR _ _ (by omega) (by omega)]; simp [f,big,tag,hh,arm,show b+r-i.val ≠ 0 by omega,show b+r-i.val-1=b+r-1-i.val by omega]
  · intro v; cases hv : H.side v
    · simpa [f,big,tag,u,hv] using hu _ (xu v).property
    · simpa [f,big,tag,hv,parent] using htp (.inr (.inl v)) (by simp [depth])

end
end E571.Route
