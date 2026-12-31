'use strict';
/* All expressions are authored in TeX. The bundled renderer produces visible
   mathematics and MathML from the same source without a network connection. */
const DiskMath = (() => {
  const cache=new Map();
  function typeset(tex,display=false){
    // Numeric readouts use a typographic minus. Keep TeX sources portable to pdfLaTeX.
    tex=tex.replaceAll('−','-');
    const key=(display?'D':'I')+tex;
    if(!cache.has(key)){
      const value=katex.renderToString(tex,{
        displayMode:display,output:'htmlAndMathml',trust:false,
        throwOnError:true,strict:'error',maxExpand:300,maxSize:20
      });
      if(cache.size>1700)cache.clear();
      cache.set(key,value);
    }
    return cache.get(key);
  }
  // An author may place \allowbreak at the boundary between two logical
  // steps. Keep one full source, even if the phone layout needs more lines.
  const variants=new Map(),labels=new Map();
  const permit='\\allowbreak ';
  function row(tex){
    if(!tex.includes(permit))return `<span class="eq-row">${typeset(tex,true)}</span>`;
    const full=tex.replaceAll(permit,'');
    const lines=tex.split(permit).map(s=>s.trim().replace(/^\\q?quad\s*/,'').replace(/\\q?quad\s*$/,'').trim());
    const stacked='\\begin{gathered}'+lines.map((s,i)=>i&&/^(?:[+-]|\\times)/.test(s)?'{}'+s:s).join('\\\\ ')+'\\end{gathered}';
    if(!labels.has(tex)){
      const index=labels.size;labels.set(tex,index);variants.set(index,{full,stacked});
    }
    const id=labels.get(tex);
    return `<span class="eq-row" data-layout="${id}">${typeset(full,true)}</span>`;
  }
  function sourceOf(el){
    return el.dataset.layout!==undefined?variants.get(+el.dataset.layout).full:el.querySelector('annotation').textContent;
  }
  function block(value){
    const rows=Array.isArray(value)?value:[value];
    if(!rows.length)return '';
    const label=document.documentElement.lang.startsWith('zh')?'查看这组公式的 LaTeX':'Show LaTeX for these equations';
    return `<span class="math-set">${rows.map(row).join('')}<button class="tex-source" type="button" title="${label}" aria-label="${label}" aria-haspopup="dialog">TeX</button></span>`;
  }
  // Text between dollar signs in the authored prose is always an inline formula.
  function prose(root){
    if(!root)return;
    const accept=node=>/\$[^$\n]+\$/.test(node.data)&&!node.parentElement.closest('.katex,svg,script,code,pre,textarea,[data-no-tex]');
    const walker=document.createTreeWalker(root,NodeFilter.SHOW_TEXT);
    const candidates=[];
    while(walker.nextNode())if(accept(walker.currentNode))candidates.push(walker.currentNode);
    for(const node of candidates){
      const fragment=document.createDocumentFragment();
      node.data.split('$').forEach((piece,i)=>{
        if(i%2===0){if(piece)fragment.append(piece);return}
        const holder=document.createElement('span');
        holder.className='tex-inline';
        holder.innerHTML=typeset(piece);
        fragment.append(holder);
      });
      node.replaceWith(fragment);
    }
  }
  function fit(root){
    if(!root)return;
    // Reset to the full expression before measuring after a width change.
    const rows=Array.from(root.querySelectorAll('.eq-row'));
    for(const el of rows){
      el.style.removeProperty('--eq-size');
      if(el.dataset.wrapped){
        el.innerHTML=typeset(sourceOf(el),true);
        delete el.dataset.wrapped;
      }
    }
    function dimensions(el){
      const box=el.querySelector('.katex-display > .katex');
      return [el,el.clientWidth,box.getBoundingClientRect().width,parseFloat(getComputedStyle(box).fontSize)];
    }
    const sizes=rows.map(dimensions);
    const compact=[];
    for(const row of sizes){
      const [el,w,content,size]=row;
      if(w&&el.dataset.layout!==undefined&&content*(16/size)>w-3){
        el.innerHTML=typeset(variants.get(+el.dataset.layout).stacked,true);
        el.dataset.wrapped='1';
        compact.push(row);
      }
    }
    for(const row of compact)row.splice(0,4,...dimensions(row[0]));
    for(const [el,w,content,size] of sizes){
      if(w&&content>w-2){
        const target=Math.min(size,Math.max(w<250?14.5:15,size*(w-3)/content));
        el.style.setProperty('--eq-size',target.toFixed(2)+'px');
      }
    }
    for(const el of rows){
      const over=el.clientWidth>0 && el.scrollWidth>el.clientWidth+2;
      el.classList.toggle('pan',over);
      if(over)el.tabIndex=0;else el.removeAttribute('tabindex');
    }
  }
  let tick;
  function refit(){
    cancelAnimationFrame(tick);
    tick=requestAnimationFrame(()=>fit(document));
  }
  function update(root=document.getElementById('main')){
    prose(root);
    fit(root);
    document.fonts.ready.then(refit);
  }
  function show(set){
    const zh=document.documentElement.lang.startsWith('zh');
    const source=Array.from(set.querySelectorAll('.eq-row'),sourceOf);
    const portable=s=>s.replace(/\\lt(?![A-Za-z])/g,'<').replace(/\\gt(?![A-Za-z])/g,'>');
    const d=document.createElement('dialog');
    d.className='latex-sheet';
    d.setAttribute('aria-labelledby','tex-hd');
    d.innerHTML=`<form method="dialog"><button class="tx-close" aria-label="${zh?'关闭':'Close'}">×</button></form>
      <h2 id="tex-hd">${zh?'LaTeX 源码':'LaTeX source'}</h2>
      <div class="tx-view"></div>
      <textarea aria-label="LaTeX" readonly spellcheck="false" wrap="soft"></textarea>
      <p class="tx-hint">${zh?'在 LaTeX 导言区加入':'Add this to the LaTeX preamble'}</p>
      <code class="tx-preamble">\\usepackage{amsmath,amssymb}</code>
      <div class="tx-actions"><button class="tx-copy button primary" type="button">${zh?'复制公式':'Copy equations'}</button><span role="status"></span></div>`;
    const field=d.querySelector('textarea');
    const tex=source.length<2?source[0]:'\\begin{gathered}\n  '+source.join(' \\\\\n  ')+'\n\\end{gathered}';
    field.value='\\[\n'+portable(tex)+'\n\\]';
    field.rows=Math.min(11,Math.max(4,field.value.split('\n').length+1));
    const preview=d.querySelector('.tx-view');
    preview.innerHTML=[...set.querySelectorAll('.eq-row')].map(el=>el.outerHTML).join('');
    d.querySelector('.tx-copy').onclick=async()=>{
      const status=d.querySelector('[role=status]');
      field.focus();field.select();
      try{
        if(!navigator.clipboard?.writeText)throw new Error('clipboard not available');
        await navigator.clipboard.writeText(field.value);
        status.textContent=zh?'已复制':'Copied';
      }catch{
        status.textContent=zh?'已选中源码，可直接复制。':'Source selected. Copy the selection.';
      }
    };
    d.onclose=()=>d.remove();
    d.onclick=e=>{if(e.target===d){
      const box=d.getBoundingClientRect();
      if(e.clientX<box.left||e.clientX>box.right||e.clientY<box.top||e.clientY>box.bottom)d.close();
    }};
    document.body.append(d);d.showModal();fit(d);
  }
  document.addEventListener('click',e=>{
    const btn=e.target.closest('.tex-source');
    if(btn)show(btn.closest('.math-set'));
  });
  document.addEventListener('toggle',e=>{if(e.target.matches('details[open]'))refit()},true);
  window.addEventListener('resize',refit);
  // Keep formula labels in the SVG coordinate system. Numeric ticks and
  // one-letter point labels remain native SVG text.
  function plot(x,y,tex,width=190,size=19,color='#163b80'){
    const ht=2.1*size;
    return `<foreignObject class="plot-math" x="${x-width/2}" y="${y-ht*.67}" width="${width}" height="${ht}">
      <div xmlns="http://www.w3.org/1999/xhtml" style="color:${color};font-size:${size}px">${typeset(tex)}</div></foreignObject>`;
  }
  return {inline:typeset,block,prose,fit,update,refit,plot};
})();
