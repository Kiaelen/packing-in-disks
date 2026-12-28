# 十块问题的既有工作与检索范围

检索截点为 2026-12-28。这里的问题允许十块单位正方形分别旋转，目标是最小化圆盘半径。只给出可行图、优化器的最佳值、平行装填的分类或有额外接触假设的下界，均无法独立解决这个问题。

## 直接相关的公开材料

- [Erich Friedman 的 Squares in Circles](https://erich-friedman.github.io/packing/squincir/) 在第十项将半径 \(3/\sqrt2\) 的构造记于 1997 年。数值和构造已有出处。[MinMax Arena 十块页面](https://minmaxarena.com/en/problems/tilted-squares-in-circle/p05-n10-v2) 在检索时列出相同的已知记录并把最优性列为开放。榜单可能滞后。
- [T.-A. Vu-Le 的研究分支及 PR 12](https://github.com/vltanh/lean4-squares-in-circles/pull/12) 是最直接的前作。[2026-10-31 存档](https://github.com/vltanh/lean4-squares-in-circles/blob/9885fcbfa8b006a29f27f4af3bc70c8cb4d23a60/research/ten/HANDOFF.md) 将一般下界列为未闭合，并记录其自身分类中还有 58 个证明分支。分类的分母不能换算成工作进度。
- 该分支已有[外心距离与圆弧化简](https://github.com/vltanh/lean4-squares-in-circles/blob/9885fcbfa8b006a29f27f4af3bc70c8cb4d23a60/research/ten/CENTER_RADIUS_REDUCTION.md)、[五内块论证](https://github.com/vltanh/lean4-squares-in-circles/blob/9885fcbfa8b006a29f27f4af3bc70c8cb4d23a60/research/ten/FIVE_CENTER_LARGE_TURNS.md)及[指定四角的等号分类](https://github.com/vltanh/lean4-squares-in-circles/blob/9885fcbfa8b006a29f27f4af3bc70c8cb4d23a60/research/ten/ANCHORED_EQUALITY_CLASSIFICATION.md)。本文明确沿用相同的测试圆，也重证了所需的四角结论。
- [Sadaka 与 Astra 的九块研究](https://github.com/RoySadaka/nine-squares-in-a-circle) 使用了有向角与链式约束。[十二块项目](https://github.com/Kiaelen/packing-in-disks/tree/924c2ea3b1ee60e140b0547a9fd77eac8eaea20c/twelve-squares) 使用径向加权方法。两者均为本研究的思路来源。

## 本稿承担的论证

本文把测试圆上的 \(45^\circ\) 界延伸到一部分中心距离小于 1 的正方形，并在局部坐标中引入第二道阈值。这样，所有取等构型都从有限穷尽的目标里分离出来。十一圆的加权不等式排除三个窄块与第四个内块共存。剩余 3+7 通过同一首尾外块的角度和圆弧联合下界、反向互补路径、有限盒覆盖排除。最后由等号圆弧强制四角，无需先指定四角或假设接触图。这条路线不按 Vu-Le 的 336 个分支逐一补全。

## 检索记录与限制

查阅公开网页、论文和预印本索引、Zenodo、GitHub 仓库、代码、提交、议题及未合并的研究分支。交叉使用 ten unit squares、10 squares、disk、circle、optimality、squincir、n=10、圆内正方形等关键词和数值。检查了十块研究分支的任务记录及已有成果范围。

[GitHub 检索表](logs/public-search.tsv) 记录 51 个公开检索式、时间、总命中数及接口的不完整标志。19 项查代码、15 项查提交、11 项查仓库、6 项查议题和 PR。三次提交检索返回不完整标志，表中保留原记录。对相同主题补查了分日期或带单边日期约束的检索，其中 `n10more0/1` 覆盖 `n10rev6`，`n10split0` 与 `n10last0` 覆盖 `n10more2` 和区间子查询。补查并不保证索引完整。各项结果有重叠，不能将行数或命中数当作独立论文数。

截至该日，所查公开材料中未找到先前完成一般十块下界的证明。检索无法排除不同表述、未被索引的分支、刚发布或未公开的工作。本稿不主张首创，也不以题库标记作为证明依据。
