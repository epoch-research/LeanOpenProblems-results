import Submission.Upper.MomWalks

/-! The collision union bound for ordered walk pairs.  Indices of the closed word
exclude its terminal vertex, which already duplicates its initial vertex. -/
namespace TuranLift.MomProof
open Finset Function

variable {V : Type} {G : SimpleGraph V} {N k : ℕ}

private def front (hk : 0 < k) (i : Fin (k+1)) : Fin (k+k) := ⟨i.val, by omega⟩
private def back (hk : 0 < k) (i : Fin (k+1)) : Fin (k+k) :=
  ⟨if i.val = 0 then 0 else k+k-i.val, by split <;> omega⟩

private theorem front_inj (hk : 0 < k) : Injective (front hk) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin (k+k) => j.val) e)

private theorem back_inj (hk : 0 < k) : Injective (back hk) := by
  intro i j e
  have h := congrArg Fin.val e
  simp only [back] at h
  apply Fin.ext; split_ifs at h <;> omega

private theorem front_back_eq (hk : 0 < k) (i j : Fin (k+1)) (e : front hk i = back hk j) :
    i = j ∧ (i = 0 ∨ i = Fin.last k) := by
  have h := congrArg Fin.val e
  simp only [front, back] at h
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
  split_ifs at h <;> omega

private theorem back_reads (hk : 0 < k) (p q : Word V k) (h0 : p 0 = q 0)
    (h1 : p (Fin.last k) = q (Fin.last k)) (i : Fin (k+1)) :
    join p (flip q) (back hk i).castSucc = q i := by
  by_cases e : i.val = 0
  · have hi : i = 0 := Fin.ext e
    subst i
    exact (join_zero p (flip q)).trans h0
  · have hidx : (back hk i).val = k+i.rev.val := by
      simp only [back, if_neg e, Fin.val_rev]; omega
    calc
      _ = get (join p (flip q)) (k+i.rev.val) (by omega) := get_eq _ (ht:=(back hk i).isLt.le) hidx
      _ = get (flip q) i.rev.val (by omega) :=
        get_join_right _ _ (h1.trans (flip_zero q).symm) _ _
      _ = q i := by change q i.rev.rev = q i; simp

private theorem clean_of_loop_inj (hk : 0 < k) (p q : Word V k) (h0 : p 0 = q 0)
    (h1 : p (Fin.last k) = q (Fin.last k))
    (h : Injective (fun i : Fin (k+k) => join p (flip q) i.castSucc)) : Clean p q := by
  have hf (i : Fin (k+1)) : join p (flip q) (front hk i).castSucc = p i :=
    get_join_left p (flip q) i.val (by omega)
  have hb := back_reads hk p q h0 h1
  exact ⟨fun i j e => front_inj hk (h ((hf i).trans (e.trans (hf j).symm))),
    fun i j e => back_inj hk (h ((hb i).trans (e.trans (hb j).symm))),
    fun i j e => front_back_eq hk i j (h ((hf i).trans (e.trans (hb j).symm)))⟩

private abbrev Sites (N : ℕ) := {s : Fin N × Fin N // s.1 < s.2}
private abbrev lo (s : Sites N) := s.val.1.val
private abbrev hi (s : Sites N) := s.val.2.val
private abbrev inside (s : Sites N) := hi s - lo s
private abbrev outside (s : Sites N) := (N - hi s) + lo s

private theorem site_lt (s : Sites N) : lo s < hi s := s.property
private theorem hi_lt (s : Sites N) : hi s < N := s.val.2.isLt

private abbrev Collision (G : SimpleGraph V) (s : Sites N) :=
  {p : Word V N // WalkOK G p ∧ p 0 = p (Fin.last N) ∧ p s.val.1.castSucc = p s.val.2.castSucc}

section Enumerate
variable [Fintype V] (G)

private noncomputable def bset (k : ℕ) (x y : V) : Finset (Word V k × Word V k) := by
  classical exact ((walks G k x y) ×ˢ (walks G k x y)).filter (fun pq => ¬Clean pq.1 pq.2)
private abbrev Source (k : ℕ) := Σ x : V, Σ y : V, ↥(bset G k x y)

private theorem src_info {x y : V} {pq : Word V k × Word V k} (h : pq ∈ bset G k x y) :
    (WalkOK G pq.1 ∧ pq.1 0 = x ∧ pq.1 (Fin.last k) = y) ∧
    (WalkOK G pq.2 ∧ pq.2 0 = x ∧ pq.2 (Fin.last k) = y) ∧ ¬Clean pq.1 pq.2 := by
  classical simpa only [bset, mem_filter, mem_product, mem_walks_iff, and_assoc] using h

private abbrev loopWord (u : Source G k) := join u.2.2.val.1 (flip u.2.2.val.2)

private theorem collision_exists (hk : 0 < k) (u : Source G k) :
    ∃ s : Sites (k+k), loopWord G u s.val.1.castSucc = loopWord G u s.val.2.castSucc := by
  by_contra! hn
  obtain ⟨⟨_,hx,hy⟩, ⟨_,hx',hy'⟩, hnc⟩ := src_info G u.2.2.property
  apply hnc (clean_of_loop_inj hk _ _ (hx.trans hx'.symm) (hy.trans hy'.symm) ?_)
  intro i j e
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ((hn ⟨(i,j),hij⟩) e).elim
  · exact hij
  · exact ((hn ⟨(j,i),hij⟩) e.symm).elim

private noncomputable def locate (hk : 0 < k) (u : Source G k) : Σ s : Sites (k+k), Collision G s :=
  ⟨(collision_exists G hk u).choose, ⟨loopWord G u, by
    obtain ⟨⟨hp,hx,hy⟩, ⟨hq,hx',hy'⟩, _⟩ := src_info G u.2.2.property
    have hm := (hy.trans hy'.symm).trans (flip_zero _).symm
    exact ⟨join_ok _ _ hp (flip_ok hq) hm,
      (join_zero ..).trans ((hx.trans hx'.symm).trans ((join_last _ _ hm).trans (flip_last _)).symm),
      (collision_exists G hk u).choose_spec⟩⟩⟩

private theorem locate_inj (hk : 0 < k) : Injective (locate G hk) := by
  rintro ⟨x,y,⟨⟨p,q⟩,h⟩⟩ ⟨x',y',⟨⟨p',q'⟩,h'⟩⟩ e
  obtain ⟨⟨_,hx,hy⟩, ⟨_,_,hyq⟩, _⟩ := src_info G h
  obtain ⟨⟨_,hx',hy'⟩, ⟨_,_,hyq'⟩, _⟩ := src_info G h'
  have eh : join p (flip q) = join p' (flip q') :=
    congrArg (fun u : Σ s : Sites (k+k), Collision G s => u.2.val) e
  obtain ⟨ep,eqf⟩ := join_inj ((hy.trans hyq.symm).trans (flip_zero _).symm)
    ((hy'.trans hyq'.symm).trans (flip_zero _).symm) eh
  have eq : q = q' := by simpa only [flip_flip] using congrArg flip eqf
  change p = p' at ep
  subst p'; subst q'
  cases hx.symm.trans hx'
  cases hy.symm.trans hy'
  rfl

private abbrev Returns (s : Sites N) := Σ v : V,
  (walks G (inside s) v v) × (walks G (outside s) v v)

private def middle (s : Sites N) (p : Word V N) :=
  seg p (lo s) (inside s) (by have := hi_lt s; have := site_lt s; dsimp [inside]; omega)
private def suffixW (s : Sites N) (p : Word V N) :=
  seg p (hi s) (N-hi s) (by have := hi_lt s; omega)
private def prefixW (s : Sites N) (p : Word V N) :=
  seg p 0 (lo s) (by have := hi_lt s; have := site_lt s; omega)

omit [Fintype V] in
private theorem end_match (s : Sites N) (p : Collision G s) :
    suffixW s p.val (Fin.last (N-hi s)) = prefixW s p.val 0 := by
  have hN := hi_lt s
  change get p.val (hi s + (N-hi s)) (by omega) = get p.val (0+0) (by omega)
  exact (get_eq _ (u:=N) (hu:=le_rfl) (by have := hi_lt s; omega)).trans p.property.2.1.symm

private def cut (s : Sites N) (p : Collision G s) : Returns G s :=
  ⟨p.val s.val.1.castSucc, ⟨middle s p.val, by
    have hst := site_lt s
    have hN := hi_lt s
    apply mem_walks_iff.mpr
    refine ⟨seg_ok _ p.property.1 _ _ _, rfl, ?_⟩
    exact (get_eq p.val (ht:=by dsimp [inside]; omega) (hu:=hN.le) (show lo s + inside s = hi s by dsimp [inside]; omega)).trans p.property.2.2.symm⟩,
  ⟨join (suffixW s p.val) (prefixW s p.val), by
    apply mem_walks_iff.mpr
    refine ⟨join_ok _ _ (seg_ok _ p.property.1 _ _ _) (seg_ok _ p.property.1 _ _ _) (end_match G s p), ?_, ?_⟩
    · exact (join_zero ..).trans p.property.2.2.symm
    · have hl := (site_lt s).trans (hi_lt s)
      exact (join_last _ _ (end_match G s p)).trans (get_eq _ (ht:=by omega) (hu:=hl.le) (Nat.zero_add (lo s)))⟩⟩

private theorem cut_inj (s : Sites N) : Injective (cut G s) := by
  intro p q e
  have ea : middle s p.val = middle s q.val := congrArg (fun u : Returns G s => u.2.1.val) e
  have eb : join (suffixW s p.val) (prefixW s p.val) = join (suffixW s q.val) (prefixW s q.val) :=
    congrArg (fun u : Returns G s => u.2.2.val) e
  obtain ⟨et,eh⟩ := join_inj (end_match G s p) (end_match G s q) eb
  apply Subtype.ext
  apply word_ext
  intro t ht
  by_cases h1 : t ≤ lo s
  · simpa only [prefixW, get_seg, Nat.zero_add] using
      congrArg (fun f : Word V (lo s) => get f t h1) eh
  · by_cases h2 : t ≤ hi s
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : lo s ≤ t)
      exact congrArg (fun f : Word V (inside s) => get f u (by dsimp [inside]; omega)) ea
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : hi s ≤ t)
      exact congrArg (fun f : Word V (N-hi s) => get f u (by omega)) et

/-- For each collision one can cut at both of its positions to get two returns to
one vertex. Summing an upper bound for these over (at most) `(k+k)^2` cuts bounds `bad`. -/
theorem bad_le_of_returns (k T : ℕ) (hk : 0 < k)
    (hb : ∀ a b, 0 < a → 0 < b → a+b = k+k → (∑ v, count G a v v * count G b v v) ≤ T) :
    bad G k ≤ (k+k)^2 * T := by
  classical
  calc
    bad G k = Fintype.card (Source G k) := by
      change (∑ x, ∑ y, (bset G k x y).card) = _
      symm
      calc
        _ = ∑ x, Fintype.card (Σ y : V, ↥(bset G k x y)) := Fintype.card_sigma
        _ = _ := sum_congr rfl fun x _ => Fintype.card_sigma.trans
          (sum_congr rfl fun y _ => Fintype.card_coe _)
    _ ≤ Fintype.card (Σ s : Sites (k+k), Collision G s) := Fintype.card_le_of_injective _ (locate_inj G hk)
    _ = ∑ s : Sites (k+k), Fintype.card (Collision G s) := Fintype.card_sigma
    _ ≤ ∑ _ : Sites (k+k), T := by
      apply sum_le_sum
      intro s _
      have hs := site_lt s
      have hN := hi_lt s
      calc
        Fintype.card (Collision G s) ≤ Fintype.card (Returns G s) := Fintype.card_le_of_injective _ (cut_inj G s)
        _ = ∑ v, count G (inside s) v v * count G (outside s) v v := by simp [Returns, count]
        _ ≤ T := hb _ _ (by dsimp [inside]; omega) (by dsimp [outside]; omega)
          (by dsimp [inside, outside]; omega)
    _ = Fintype.card (Sites (k+k)) * T := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by
      simpa [sq] using Fintype.card_le_of_injective (Subtype.val : Sites (k+k) → Fin (k+k) × Fin (k+k)) Subtype.val_injective)

end Enumerate
end TuranLift.MomProof
