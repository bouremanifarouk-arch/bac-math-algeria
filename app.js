/* BAC Math Algeria — واجهة المتصفح دون Python أو خادم */
"use strict";
let currentExpression = "", currentMode = "normal", showHorizontal = true, study = null;
const field = document.getElementById("functionInput");
const statusBox = document.getElementById("status");
const workspace = document.getElementById("workspace");
const M = s => window.katex ? `<span dir="ltr">${katex.renderToString(String(s),{throwOnError:false,strict:false})}</span>` : `<span dir="ltr">${s}</span>`;
const card = (t,b) => `<div class="result-card"><h3>${t}</h3><div class="ltr">${b}</div></div>`;
const esc = s => String(s).replace(/[&<>"']/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]));
function showSection(id, element) {
 document.querySelectorAll(".section").forEach(s=>s.classList.remove("active"));
 document.querySelectorAll(".tab").forEach(t=>t.classList.remove("active"));
 document.getElementById(id).classList.add("active"); element.classList.add("active");
 if(id==="graphSection") drawGraph(); if(id==="transform") drawMode(currentMode);
}
function clearAll(){currentExpression="";study=null;if(field.setValue)field.setValue("");else field.textContent="";workspace.classList.add("hidden");statusBox.textContent="";if(window.Plotly){Plotly.purge("graph");Plotly.purge("transformGraph");}}
function render(d){
 const list=a=>a&&a.length?a.join("<br>"):"لا شيء مثبت";
 document.getElementById("analysisResults").innerHTML=
  card("الدالة",M("f(x)="+d.function))+card("مجال التعريف",M("D_f="+d.domain))+
  card("النهايات",list((d.limits||[]).map(l=>M(`\\lim_{x\\to ${l[0]}}f(x)=${l[1]}`))))+
  card("المشتقة الأولى",M("f'(x)="+d.d1))+card("المشتقة الثانية",M("f''(x)="+d.d2))+
  card("حلول f(x)=0",M(d.zeros))+card("المقاربات",list((d.asymptotes||[]).map(a=>esc(a.kind)+": "+M(a.tex))))+
  card("نقاط الانعطاف",d.inflections?list(d.inflections.map(p=>M(`(${p[0]},\\ ${p[1]})`))):"غير محسومة")+
  card("التحدب والتقعر",d.convexity?list(d.convexity.map(c=>M(`]${c[0]};${c[1]}[`)+" "+esc(c[2]))):"غير محسوم")+
  card("التناظر والدورية",esc(d.parity)+"<br>"+(d.period?"الدور: "+M(d.period):"لم يُكتشف دور"))+
  ((d.notes||[]).length?card("ملاحظات",d.notes.map(esc).join("<br>")):"");
 document.getElementById("variationResults").innerHTML=
  card("حلول f'(x)=0",M(d.critical||"?"))+
  (d.table?card("جدول التغيرات (مجالاً مجالاً)",`<table><tr><th>المجال</th><th>إشارة f′</th><th>تغير f</th></tr>${d.table.map(r=>`<tr><td>${M(`]${r.a};${r.b}[`)}</td><td>${esc(r.sign)}</td><td>${M(r.fa+(r.sign==="+"?"\\nearrow ":r.sign==="−"?"\\searrow ":"\\to ")+r.fb)}</td></tr>`).join("")}</table>`):"")+
  card("القيم الحدية",list((d.extrema||[]).map(e=>esc(e[0])+": "+M(`f(${e[1]})=${e[2]}`))));
}
function analyzeFunction(){
 const expression=(field.getValue?field.getValue("ascii-math"):field.textContent||"").trim();
 if(!expression){statusBox.textContent="أدخل الدالة أولاً.";return;}
 const button=document.getElementById("analyzeButton");button.disabled=true;statusBox.textContent="جارٍ إجراء الدراسة الرمزية...";workspace.classList.add("hidden");
 try{const data=window.MathEngine.analyzeFunction(expression);currentExpression=expression;study=data;render(data);workspace.classList.remove("hidden");statusBox.textContent="اكتملت الدراسة الرمزية.";}
 catch(error){statusBox.textContent="خطأ: "+(error.message||"تعذر تحليل الدالة");}
 finally{button.disabled=false;}
}
function numeric(e,x){
 if(!e) return NaN;
 switch(e.t){
  case "n": return Number(e.p)/Number(e.q);
  case "c": return e.v.toLowerCase()==="pi"?Math.PI:Math.E;
  case "x": return x;
  case "+": return e.a.reduce((s,a)=>s+numeric(a,x),0);
  case "*": return e.a.reduce((s,a)=>s*numeric(a,x),1);
  case "^": return Math.pow(numeric(e.b,x),numeric(e.e,x));
  case "f": {const v=numeric(e.u,x);switch(e.f){case "ln":case "log":return Math.log(v);case "sqrt":return Math.sqrt(v);case "abs":case "Abs":return Math.abs(v);case "sin":return Math.sin(v);case "cos":return Math.cos(v);case "tan":return Math.tan(v);case "asin":return Math.asin(v);case "acos":return Math.acos(v);case "atan":return Math.atan(v);case "sinh":return Math.sinh(v);case "cosh":return Math.cosh(v);case "tanh":return Math.tanh(v);case "exp":return Math.exp(v);default:return NaN;}}
  default:return NaN;
 }
}
function getPlot(mode){
 const left=Number(document.getElementById("left").value),right=Number(document.getElementById("right").value),m=Number(document.getElementById("mValue").value),tRaw=document.getElementById("tValue").value;
 if(![left,right,m].every(Number.isFinite)||left>=right)throw Error("تحقق من المجال وقيمة m.");
 const parsed=window.MathEngine.parseFunction(currentExpression);let f=parsed.f;
 const xs=[],ys=[],count=700,step=(right-left)/(count-1);
 for(let i=0;i<count;i++){const v=left+i*step,u=mode==="f_abs_x"?Math.abs(v):v;let y=numeric(f,u);if(mode==="abs_f")y=Math.abs(y);if(!Number.isFinite(y)||Math.abs(y)>1e7)y=null;xs.push(v);ys.push(y);}
 let tangent=null;
 if(tRaw!==""&&mode==="normal"){
  const t=Number(tRaw),h=1e-5*Math.max(1,Math.abs(t)),y0=numeric(f,t),yl=numeric(f,t-h),yr=numeric(f,t+h);
  if(Number.isFinite(y0)&&Number.isFinite(yl)&&Number.isFinite(yr)){const a=(yr-yl)/(2*h);tangent={a,b:y0-a*t,tex:`y=${a.toFixed(6)}(x-${t})+${y0.toFixed(6)}`};}
 }
 return{x:xs,y:ys,m,tangent};
}
function drawGraph(){
 if(!currentExpression)return;const graph=document.getElementById("graph");
 try{const data=getPlot("normal"),traces=[{x:data.x,y:data.y,type:"scatter",mode:"lines",name:"C_f",connectgaps:false,line:{color:"#22d3ee",width:3}}];
  if(showHorizontal)traces.push({x:[data.x[0],data.x[data.x.length-1]],y:[data.m,data.m],type:"scatter",mode:"lines",name:"y = m",line:{color:"#fbbf24",dash:"dash",width:2}});
  const ends=[data.x[0],data.x[data.x.length-1]],line=(a,b,name)=>traces.push({x:ends,y:ends.map(v=>a*v+b),mode:"lines",name,line:{color:"#94a3b8",dash:"dot"}});
  (study.asymptotes||[]).forEach(s=>{if("x" in s&&Number.isFinite(s.x))traces.push({x:[s.x,s.x],y:[-20,20],mode:"lines",name:s.tex,line:{color:"#94a3b8",dash:"dot"}});else if(Number.isFinite(s.a)&&Number.isFinite(s.b))line(s.a,s.b,s.kind);});
  if(data.tangent)line(data.tangent.a,data.tangent.b,"المماس");
  const px=[];if(showHorizontal)for(let i=1;i<data.x.length;i++){const u=data.y[i-1],v=data.y[i];if(u===null||v===null||(u-data.m)*(v-data.m)>0||u===v)continue;px.push(data.x[i-1]+(data.m-u)*(data.x[i]-data.x[i-1])/(v-u));}
  if(showHorizontal)traces.push({x:px,y:px.map(()=>data.m),mode:"markers",name:"التقاطع التقريبي",marker:{size:9,color:"#fbbf24"}});
  document.getElementById("graphInfo").innerHTML="فواصل التقاطع التقريبية: "+(px.map(v=>v.toFixed(3)).join(" ، ")||"لا شيء")+(data.tangent?"<br>مماس عددي تقريبي عند x₀":"");
  if(!window.Plotly){graph.textContent="تعذر تحميل مكتبة الرسم Plotly. تحقق من اتصال الإنترنت ثم أعد فتح الصفحة.";return;}
  Plotly.newPlot(graph,traces,{paper_bgcolor:"#131f33",plot_bgcolor:"#0b1220",font:{color:"#e5edf7"},xaxis:{title:"x",zeroline:true,gridcolor:"#263750"},yaxis:{title:"f(x)",zeroline:true,gridcolor:"#263750"},margin:{t:25,l:45,r:15,b:45},legend:{orientation:"h"}},{responsive:true});
 }catch(error){graph.textContent=error.message;}
}
function toggleM(){showHorizontal=!showHorizontal;drawGraph();}
function drawMode(mode){if(!currentExpression)return;currentMode=mode;const graph=document.getElementById("transformGraph");try{const data=getPlot(mode);if(!window.Plotly){graph.textContent="تعذر تحميل مكتبة الرسم Plotly.";return;}Plotly.newPlot(graph,[{x:data.x,y:data.y,type:"scatter",mode:"lines",name:mode==="f_abs_x"?"f(|x|)":mode==="abs_f"?"|f(x)|":"f(x)",connectgaps:false,line:{color:"#34d399",width:3}}],{paper_bgcolor:"#131f33",plot_bgcolor:"#0b1220",font:{color:"#e5edf7"},xaxis:{title:"x",zeroline:true,gridcolor:"#263750"},yaxis:{title:"y",zeroline:true,gridcolor:"#263750"},margin:{t:20,l:45,r:15,b:45}},{responsive:true});}catch(error){graph.textContent=error.message;}}
