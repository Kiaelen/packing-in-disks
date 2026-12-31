'use strict';
/*
 * Gallery catalogue. Keep existing keys and URLs stable. To add a case, append
 * a record inside its family. Groups, comparisons and the bibliography follow
 * the data, including when a family grows past its first row.
 *
 * A record can also stand alone. Supply a unique key, both languages of name,
 * caption and idea, a side-one geometry adapter (original, corners, radii,
 * inspect), n, symbol and unit area. For a separate essay supply a links(ui)
 * function returning {story,proof,paper,verify,lean}; omit any unavailable
 * resources. Only a new story is required. The gallery never guesses a family
 * from the number of pieces. New multi-page lessons may use their own routes.
 *
 * For a new case in an existing family you can set radius and override geometry
 * on that row. Return tile positions from geometry.original(n), an ordered
 * vertex list from geometry.corners(pose), and {outside,wall} from inspect.
 * Each wall contact is [tileIndex, point]. Positions are in unit side lengths.
 * Use an areaNote language pair and totalAreaLabel for a custom area formula.
 * Give a future standalone entry links such as
 *   links: ui => ({story: ui.t('./next/en.html', './next/zh.html')})
 * and include that essay in the site and offline archive together.
 */
const PackingCatalogue=(()=>{
 // The ten-square family has linear constraints on all six coordinates.
 // Easing between two of its packings therefore preserves every constraint.
 function glide(t){
   const target=Pack.motion(10,t);
   if(t>=1)return target;
   const sample=Pack.original(10),q=t*t*(3-2*t);
   return target.map((p,i)=>p.map((x,j)=>sample[i][j]+q*(x-sample[i][j])));
 }
 const squares={id:'squares',label:['Squares','正方形'],symbol:'R',area:1,geometry:Pack,
 items:[
  {key:'sq10',n:10,name:['Ten squares','十块正方形'],caption:['Six pieces can slide','六块仍能滑动'],
   idea:['A unit chord turns non-overlap into a bound on the number of arcs around a circle.','用一条单位弦，把不重叠变成一圈圆弧的计数问题。'],
   move:glide,free:Pack.movers(10)},
  {key:'sq11',n:11,name:['Eleven squares','十一块正方形'],caption:['One hidden slider','藏着一块滑块'],
   idea:['Three rays divide the outer tiles into groups. The order around the circle narrows the possible arrangements.','三条射线给外圈分组。沿圆周的排列次序把无数种摆法归到少数几类。'],
   move:t=>Pack.motion(11,t),free:Pack.movers(11)},
  {key:'sq12',n:12,name:['Twelve squares','十二块正方形'],caption:['A rigid cross','一个刚性十字'],
   idea:['One weighted count requires four inner tiles. A second forces equality for every tile.','一次加权计数要求至少四块在里面，第二次迫使每一块都取等。']}
 ]};
 const hexagons={id:'hexagons',label:['Regular hexagons','正六边形'],symbol:'H',area:3*Math.sqrt(3)/2,geometry:Hex,
 items:[
  {key:'hex4',n:4,name:['Four hexagons','四块正六边形'],caption:['Sides and tips alternate','平边与尖角交替'],
   idea:['Assign a direction to each tile so that a separating line forces a gap of at least 90°.','给每块选一根指针，借助分离线推出任意两根指针至少相隔 90°。']},
  {key:'hex5',n:5,name:['Five hexagons','五块正六边形'],caption:['A pentagon inside','中间藏着正五边形'],
   idea:['A line can pivot through 12° at a single contact. A trigonometric bound has to allow that whole interval.','在一个接触点上，分离线能转动整整 12°。三角函数上界必须容得下这段取等区间。']}
 ]};
 const groups=[squares,hexagons];
 function catalogue(ui){
   return groups.map(({items,...family})=>({...family,items:items.map(entry=>{
     const {n,key,name,caption,idea,links}=entry;
     const geometry=entry.geometry||family.geometry;
     const paths=links?links(ui):{story:ui.url('story',n),proof:ui.url('proof',n),guide:ui.url('proof',n,'guide'),verify:ui.url('verify',n),paper:ui.paper(n),lean:ui.lean(n)+'Solution.lean'};
     return {...family,free:[],...entry,key,n,geometry,radius:entry.radius??geometry.radii[n],
       name:ui.t(...name),caption:ui.t(...caption),idea:ui.t(...idea),paths};
   })}));
 }
 return {groups,catalogue};
})();
