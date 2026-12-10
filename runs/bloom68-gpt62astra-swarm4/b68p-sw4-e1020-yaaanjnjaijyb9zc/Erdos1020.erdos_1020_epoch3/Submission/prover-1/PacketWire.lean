import Submission.PacketFlow

/-!
# Compact binary data for packet certificates

These total functions only decode untrusted data. No soundness property of
the codec is required: the resulting `Tree` and `Cuts` are checked again by
`RankFourFlow.sound`. Variable-length tree blocks include their left-child
bit lengths, so decoding requires recursion only on the depth.
-/
namespace Erdos1020.RankFourFlow.Wire

def field (buf offset width : ℕ) : ℕ := (buf >>> offset) % (1 <<< width)

def pays (ib wb : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n+1, buf => (field buf 0 ib,field buf ib wb) :: pays ib wb n (buf >>> (ib+wb))

def tree (ib wb : ℕ) : ℕ → ℕ → Tree
  | 0, _ => .pay []
  | dep+1, buf =>
    if buf%2 = 0 then .pay (pays ib wb (field buf 1 4) (buf >>> 5))
    else .fork (field buf 1 2) (field buf 3 7)
      (tree ib wb dep (buf >>> 24)) (tree ib wb dep (buf >>> (24 + field buf 10 14)))

private def ids (ib : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, buf =>
    let t := ids ib n (buf >>> ib)
    let i := field buf 0 ib
    if i = 0 then t else (i-1) :: t

private def packs : ℕ → ℕ → List Packet
  | 0, _ => []
  | n+1, buf =>
    let t := packs n (buf >>> 33)
    let m := field buf 0 5
    if m = 0 then t else (m,field buf 5 28) :: t

def cut (ib wb buf : ℕ) : Cut :=
  ⟨field buf 0 wb, ids ib 3 (buf >>> wb), packs 3 (buf >>> (wb+3*ib))⟩

def cuts (ib wb : ℕ) : ℕ → ℕ → Cuts
  | 0, buf => .leaf (cut ib wb buf)
  | dep+1, buf => .join (cuts ib wb dep buf)
      (cuts ib wb dep (buf >>> ((wb+3*ib+99) <<< dep)))

/-- Replay a large certificate in independently kernel-checked subtrees;
only the bounds at chunk boundaries are compared by definitional equality. -/
theorem forkOK {tab n w₁ w₂ D ax s : ℕ} {a b : Tree} {l u : RankFourBox.Tuple}
    (ha : a.ok tab n w₁ w₂ D l (leftEnd u ax s)) (hb : b.ok tab n w₁ w₂ D (rightStart l ax s) u) :
    (Tree.fork ax s a b).ok tab n w₁ w₂ D l u := Bool.and_eq_true_iff.mpr ⟨ha,hb⟩

theorem joinOK {tab k : ℕ} {a b : Cuts} (ha : a.ok k tab) (hb : b.ok k tab) :
    (a.join b).ok k tab := Bool.and_eq_true_iff.mpr ⟨ha,hb⟩
end Erdos1020.RankFourFlow.Wire
